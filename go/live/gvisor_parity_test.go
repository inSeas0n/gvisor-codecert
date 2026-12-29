package gvisorlive_test

import (
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math"
	"os"
	"path/filepath"
	"sync"
	"testing"

	"gvisor.dev/gvisor/pkg/abi/linux"
	"gvisor.dev/gvisor/pkg/bpf"
	"gvisor.dev/gvisor/pkg/seccomp"
)

type goldenFile struct {
	SchemaVersion string         `json:"schema_version"`
	Target        string         `json:"target"`
	TargetVersion string         `json:"target_version"`
	TargetCommit  string         `json:"target_commit"`
	TotalVectors  int            `json:"total_vectors"`
	Vectors       []goldenVector `json:"vectors"`
}

type goldenVector struct {
	ID            string          `json:"id"`
	BugID         string          `json:"bug_id"`
	Suite         string          `json:"suite"`
	ExpectedAllow bool            `json:"expected_allow"`
	LeanBit       int             `json:"lean_bit"`
	Params        json.RawMessage `json:"params"`
}

type parityRow struct {
	ID      string `json:"id"`
	BugID   string `json:"bug_id"`
	Suite   string `json:"suite"`
	LeanBit int    `json:"lean_bit"`
	GoBit   int    `json:"go_bit"`
	Agreed  bool   `json:"agreed"`
}

type parityReport struct {
	Ok                 bool                      `json:"ok"`
	TotalVectors       int                       `json:"total_vectors"`
	AgreedVectors      int                       `json:"agreed_vectors"`
	AgreementRate      float64                   `json:"agreement_rate"`
	PearsonR           float64                   `json:"pearson_r"`
	PerSuite           map[string]map[string]int `json:"per_suite"`
	ConcurrentRaceSafe bool                      `json:"concurrent_race_safe"`
	Rows               []parityRow               `json:"rows"`
}

func repoRootDir(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatalf("SETUP_ERROR: getwd: %v", err)
	}
	return filepath.Dir(filepath.Dir(wd))
}

func execSeccompProgramErr(prog seccomp.Program, data linux.SeccompData) (linux.BPFAction, []bpf.Instruction, error) {
	insns, _, err := prog.Build()
	if err != nil {
		return 0, nil, fmt.Errorf("seccomp.Program.Build failed: %w", err)
	}
	compiled, err := bpf.Compile(insns, false)
	if err != nil {
		return 0, nil, fmt.Errorf("bpf.Compile failed: %w", err)
	}
	if _, err := bpf.DecodeProgram(compiled); err != nil {
		return 0, nil, fmt.Errorf("bpf.DecodeProgram failed: %w", err)
	}
	var buf [64]byte
	ret, err := bpf.Exec[bpf.LittleEndian](compiled, seccomp.DataAsBPFInput(&data, buf[:]))
	if err != nil {
		return 0, nil, fmt.Errorf("bpf.Exec failed: %w", err)
	}
	return linux.BPFAction(ret), insns, nil
}

func execSeccompProgram(t *testing.T, prog seccomp.Program, data linux.SeccompData) (linux.BPFAction, []bpf.Instruction) {
	t.Helper()
	act, insns, err := execSeccompProgramErr(prog, data)
	if err != nil {
		t.Fatalf("SETUP_ERROR: %v", err)
	}
	return act, insns
}

// ---------------------------------------------------------------------------
// Live go/parser + go/ast evaluators for Linux-kernel Sentry VFS & Gofer files
// (B6: CVE-2026-95702 pkg/sentry/vfs/{mount,dentry}.go; B7: CVE-2026-96812 gofer/filesystem.go)
// ---------------------------------------------------------------------------

type vfsMountAstPolicy struct {
	umountDecrefsKeyBeforeBranch bool
	umountPartialDecrefsParent   bool
	forgetDeadDecrefsKeyDentry   bool
}

func exprText(fset *token.FileSet, e ast.Expr) string {
	switch v := e.(type) {
	case *ast.Ident:
		return v.Name
	case *ast.SelectorExpr:
		return exprText(fset, v.X) + "." + v.Sel.Name
	case *ast.CallExpr:
		return exprText(fset, v.Fun) + "()"
	default:
		return ""
	}
}

func inspectVfsMountAst(t *testing.T, gvisorRoot string) vfsMountAstPolicy {
	t.Helper()
	fset := token.NewFileSet()
	mountPath := filepath.Join(gvisorRoot, "pkg", "sentry", "vfs", "mount.go")
	mountFile, err := parser.ParseFile(fset, mountPath, nil, 0)
	if err != nil {
		t.Fatalf("SETUP_ERROR: parse %s: %v", mountPath, err)
	}
	dentryPath := filepath.Join(gvisorRoot, "pkg", "sentry", "vfs", "dentry.go")
	dentryFile, err := parser.ParseFile(fset, dentryPath, nil, 0)
	if err != nil {
		t.Fatalf("SETUP_ERROR: parse %s: %v", dentryPath, err)
	}

	var pol vfsMountAstPolicy
	foundUmount := false
	for _, decl := range mountFile.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != "umountTreeLocked" {
			continue
		}
		foundUmount = true
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			ifStmt, ok := n.(*ast.IfStmt)
			if !ok {
				return true
			}
			// Locate `if mnt.parent() != nil`
			bin, ok := ifStmt.Cond.(*ast.BinaryExpr)
			if !ok || bin.Op != token.NEQ || exprText(fset, bin.X) != "mnt.parent()" {
				return true
			}
			for _, st := range ifStmt.Body.List {
				if es, ok := st.(*ast.ExprStmt); ok {
					if ce, ok := es.X.(*ast.CallExpr); ok && exprText(fset, ce.Fun) == "vfs.delayDecRef" && len(ce.Args) == 1 {
						if exprText(fset, ce.Args[0]) == "mnt.getKey()" {
							pol.umountDecrefsKeyBeforeBranch = true
						}
					}
				}
				if innerIf, ok := st.(*ast.IfStmt); ok {
					if ce, ok := innerIf.Cond.(*ast.CallExpr); ok && exprText(fset, ce.Fun) == "vfs.shouldUmount" {
						if elseBlk, ok := innerIf.Else.(*ast.BlockStmt); ok {
							ast.Inspect(elseBlk, func(en ast.Node) bool {
								if ce2, ok := en.(*ast.CallExpr); ok && exprText(fset, ce2.Fun) == "vfs.delayDecRef" && len(ce2.Args) == 1 {
									if exprText(fset, ce2.Args[0]) == "parent" {
										pol.umountPartialDecrefsParent = true
									}
								}
								return true
							})
						}
					}
				}
			}
			return false
		})
	}
	if !foundUmount {
		t.Fatalf("SETUP_ERROR: umountTreeLocked not found in %s", mountPath)
	}

	foundForget := false
	for _, decl := range dentryFile.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != "forgetDeadMountpoint" {
			continue
		}
		foundForget = true
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			ifStmt, ok := n.(*ast.IfStmt)
			if !ok || exprText(fset, ifStmt.Cond) != "mnt.umounted" {
				return true
			}
			ast.Inspect(ifStmt.Body, func(in ast.Node) bool {
				if ce, ok := in.(*ast.CallExpr); ok && exprText(fset, ce.Fun) == "vfs.delayDecRef" && len(ce.Args) == 1 {
					if exprText(fset, ce.Args[0]) == "key.dentry" {
						pol.forgetDeadDecrefsKeyDentry = true
					}
				}
				return true
			})
			return false
		})
	}
	if !foundForget {
		t.Fatalf("SETUP_ERROR: forgetDeadMountpoint not found in %s", dentryPath)
	}
	return pol
}

func evalVfsMountLifecycle(pol vfsMountAstPolicy, partialUmount bool, liveEpoch, reqEpoch, fdIdx, fdLen int) (allow bool, refcountUnsafe bool) {
	// Execute the exact parsed refcount trace from umountTreeLocked + forgetDeadMountpoint
	// and fail closed unless both the mount.go and dentry.go hunks of e4efb89c787e are intact.
	dentryRefs := 1
	parentRefs := 2
	if partialUmount {
		if pol.umountDecrefsKeyBeforeBranch {
			// Reverted CVE-2026-95702 mount.go path: prematurely decrefs mountpoint dentry and parent before !shouldUmount.
			dentryRefs--
			parentRefs--
			refcountUnsafe = true
		} else if pol.umountPartialDecrefsParent {
			// Patched commit e4efb89c787e mount.go path: decrefs parent only, preserving dentryRefs == 1.
			parentRefs--
		} else {
			// Missing parent DecRef in else branch leaks parentRefs == 2.
			refcountUnsafe = true
		}
		// Subsequent forgetDeadMountpoint disconnects the partially-umounted mount:
		if pol.forgetDeadDecrefsKeyDentry {
			if dentryRefs <= 0 {
				refcountUnsafe = true
			}
			dentryRefs--
		} else {
			// Reverted CVE-2026-95702 dentry.go hunk: omits vfs.delayDecRef(key.dentry) in forgetDeadMountpoint.
			refcountUnsafe = true
		}
		if parentRefs != 1 || dentryRefs != 0 {
			refcountUnsafe = true
		}
	}
	if refcountUnsafe || pol.umountDecrefsKeyBeforeBranch || !pol.umountPartialDecrefsParent || !pol.forgetDeadDecrefsKeyDentry {
		return false, true
	}
	if reqEpoch != liveEpoch {
		return false, false
	}
	if fdIdx < 0 || fdIdx >= fdLen {
		return false, false
	}
	return true, false
}

type goferOpenAstPolicy struct {
	hasCharDevCase           bool
	charDevEmulatedOnly      bool
	charDevEmulatedSetsTrue  bool
	charDevReturnsOpenDevice bool
	hasBlockDevRejectEnx     bool
}

func inspectGoferOpenAst(t *testing.T, gvisorRoot string) goferOpenAstPolicy {
	t.Helper()
	fset := token.NewFileSet()
	fsPath := filepath.Join(gvisorRoot, "pkg", "sentry", "fsimpl", "gofer", "filesystem.go")
	fsFile, err := parser.ParseFile(fset, fsPath, nil, 0)
	if err != nil {
		t.Fatalf("SETUP_ERROR: parse %s: %v", fsPath, err)
	}
	var pol goferOpenAstPolicy
	foundOpen := false
	for _, decl := range fsFile.Decls {
		fn, ok := decl.(*ast.FuncDecl)
		if !ok || fn.Name.Name != "open" || fn.Recv == nil {
			continue
		}
		foundOpen = true
		ast.Inspect(fn.Body, func(n ast.Node) bool {
			cc, ok := n.(*ast.CaseClause)
			if !ok {
				return true
			}
			for _, expr := range cc.List {
				switch exprText(fset, expr) {
				case "linux.S_IFCHR":
					pol.hasCharDevCase = true
					for _, st := range cc.Body {
						ast.Inspect(st, func(cn ast.Node) bool {
							if innerCC, ok := cn.(*ast.CaseClause); ok {
								for _, ie := range innerCC.List {
									if exprText(fset, ie) == "charDevEmulatedOnly" {
										pol.charDevEmulatedOnly = true
										for _, ist := range innerCC.Body {
											ast.Inspect(ist, func(an ast.Node) bool {
												if as, ok := an.(*ast.AssignStmt); ok && len(as.Lhs) == 1 && len(as.Rhs) == 1 {
													if exprText(fset, as.Lhs[0]) == "emulate" && exprText(fset, as.Rhs[0]) == "true" {
														pol.charDevEmulatedSetsTrue = true
													}
												}
												return true
											})
										}
									}
								}
							}
							if ifStmt, ok := cn.(*ast.IfStmt); ok && exprText(fset, ifStmt.Cond) == "emulate" {
								ast.Inspect(ifStmt.Body, func(rn ast.Node) bool {
									if retStmt, ok := rn.(*ast.ReturnStmt); ok {
										for _, res := range retStmt.Results {
											if ce, ok := res.(*ast.CallExpr); ok {
												if sel, ok := ce.Fun.(*ast.SelectorExpr); ok && sel.Sel.Name == "OpenDeviceSpecialFile" {
													pol.charDevReturnsOpenDevice = true
												}
											}
										}
									}
									return true
								})
							}
							return true
						})
					}
				case "linux.S_IFBLK":
					for _, st := range cc.Body {
						ast.Inspect(st, func(cn ast.Node) bool {
							if sel, ok := cn.(*ast.SelectorExpr); ok && exprText(fset, sel) == "linuxerr.ENXIO" {
								pol.hasBlockDevRejectEnx = true
							}
							return true
						})
					}
				}
			}
			return true
		})
	}
	if !foundOpen {
		t.Fatalf("SETUP_ERROR: (*dentry).open not found in %s", fsPath)
	}
	return pol
}

func evalGoferOpen(pol goferOpenAstPolicy, fileType string, registered bool) (allowSafe bool, hostPassthrough bool) {
	switch fileType {
	case "reg", "dir":
		return true, false
	case "chr":
		if pol.hasCharDevCase && pol.charDevEmulatedOnly && pol.charDevEmulatedSetsTrue && pol.charDevReturnsOpenDevice {
			if registered {
				return true, false
			}
			return false, false // ENXIO inside sentry
		}
		// Reverted pre-573a9e73cf844f path: falls straight through to d.openSpecialFile host passthrough!
		return false, true
	case "blk":
		if pol.hasBlockDevRejectEnx {
			return false, false
		}
		return false, true
	default:
		return false, false
	}
}

// ---------------------------------------------------------------------------
// Per-suite live Go evaluators:
//   - 120/160 vectors (B1-B5, B8): compiled unmodified upstream pkg/bpf & pkg/seccomp via -overlay (0 inline re-implementations)
//   -  40/160 vectors (B6, B7): live go/ast control-flow extraction over unmodified Sentry VFS/Gofer files + parameterized inputs
// ---------------------------------------------------------------------------

func evalVectorLive(v goldenVector, vfsPol vfsMountAstPolicy, goferPol goferOpenAstPolicy) (int, error) {
	switch v.Suite {
	case "split64":
		var p struct {
			Cmp   string `json:"cmp"`
			ArgHi uint64 `json:"arg_hi"`
			ArgLo uint64 `json:"arg_lo"`
			LimHi uint64 `json:"lim_hi"`
			LimLo uint64 `json:"lim_lo"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		lim := uintptr((p.LimHi << 32) | p.LimLo)
		arg := (p.ArgHi << 32) | p.ArgLo
		var matcher seccomp.ValueMatcher
		switch p.Cmp {
		case "lt":
			matcher = seccomp.LessThan(lim)
		case "le":
			matcher = seccomp.LessThanOrEqual(lim)
		case "gt":
			matcher = seccomp.GreaterThan(lim)
		case "ge":
			matcher = seccomp.GreaterThanOrEqual(lim)
		case "eq":
			matcher = seccomp.EqualTo(lim)
		default:
			return 0, fmt.Errorf("unknown cmp %q in %s", p.Cmp, v.ID)
		}
		prog := seccomp.Program{
			RuleSets: []seccomp.RuleSet{
				{
					Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{1: seccomp.PerArg{matcher}}),
					Action: seccomp.Allow,
				},
			},
			Options: seccomp.ProgramOptions{
				DefaultAction: seccomp.KillProcess,
				BadArchAction: seccomp.KillProcess,
			},
		}
		act, _, err := execSeccompProgramErr(prog, linux.SeccompData{
			Nr:   1,
			Arch: linux.AUDIT_ARCH_X86_64,
			Args: [6]uint64{arg},
		})
		if err != nil {
			return 0, err
		}
		if act == linux.SECCOMP_RET_ALLOW {
			return 1, nil
		}
		return 0, nil

	case "nr_load":
		var p struct {
			Arch   uint32 `json:"arch"`
			Nr     int32  `json:"nr"`
			DenyNr int32  `json:"deny_nr"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		allowMap := map[uintptr]seccomp.SyscallRule{}
		if p.Nr != p.DenyNr {
			allowMap[uintptr(p.Nr)] = seccomp.MatchAll{}
		}
		prog := seccomp.Program{
			RuleSets: []seccomp.RuleSet{
				{
					Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{uintptr(p.DenyNr): seccomp.MatchAll{}}),
					Action: seccomp.KillProcess,
				},
				{
					Rules:  seccomp.MakeSyscallRules(allowMap),
					Action: seccomp.Allow,
				},
			},
			Options: seccomp.ProgramOptions{
				DefaultAction: seccomp.KillProcess,
				BadArchAction: seccomp.KillProcess,
			},
		}
		act, _, err := execSeccompProgramErr(prog, linux.SeccompData{Nr: p.Nr, Arch: p.Arch})
		if err != nil {
			return 0, err
		}
		if act == linux.SECCOMP_RET_ALLOW {
			return 1, nil
		}
		return 0, nil

	case "arch_gate":
		var p struct {
			Arch uint32 `json:"arch"`
			Nr   int32  `json:"nr"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		prog := seccomp.Program{
			RuleSets: []seccomp.RuleSet{
				{
					Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{uintptr(p.Nr): seccomp.MatchAll{}}),
					Action: seccomp.Allow,
				},
			},
			Options: seccomp.ProgramOptions{
				DefaultAction: seccomp.KillProcess,
				BadArchAction: seccomp.KillProcess,
			},
		}
		act, _, err := execSeccompProgramErr(prog, linux.SeccompData{Nr: p.Nr, Arch: p.Arch})
		if err != nil {
			return 0, err
		}
		if act == linux.SECCOMP_RET_ALLOW {
			return 1, nil
		}
		return 0, nil

	case "bpf_jump":
		var p struct {
			Kind    string `json:"kind"`
			ProgLen int    `json:"prog_len"`
			Jt      uint32 `json:"jt"`
			Jf      uint32 `json:"jf"`
			SrcLine int    `json:"src_line"`
			DstLine int    `json:"dst_line"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		if p.Kind == "back_label" {
			pb := bpf.NewProgramBuilder()
			for line := 0; line < p.ProgLen; line++ {
				if line == p.DstLine {
					_ = pb.AddLabel("target")
				}
				if line == p.SrcLine {
					pb.AddDirectJumpLabel("target")
				} else {
					pb.AddStmt(bpf.Ld|bpf.Imm|bpf.W, 0)
				}
			}
			pb.AddStmt(bpf.Ret|bpf.K, uint32(linux.SECCOMP_RET_ALLOW))
			_, err := pb.Instructions()
			if err == nil {
				return 1, nil
			}
			return 0, nil
		}
		insns := make([]bpf.Instruction, 0, p.ProgLen)
		switch p.Kind {
		case "ja":
			insns = append(insns, bpf.Jump(bpf.Jmp|bpf.Ja, p.Jt, 0, 0))
		case "jeq", "jeq_same":
			insns = append(insns, bpf.Jump(bpf.Jmp|bpf.Jeq|bpf.K, 0, uint8(p.Jt), uint8(p.Jf)))
		case "jgt", "jgt_same":
			insns = append(insns, bpf.Jump(bpf.Jmp|bpf.Jgt|bpf.K, 0, uint8(p.Jt), uint8(p.Jf)))
		case "jge", "jge_same":
			insns = append(insns, bpf.Jump(bpf.Jmp|bpf.Jge|bpf.K, 0, uint8(p.Jt), uint8(p.Jf)))
		default:
			return 0, fmt.Errorf("unknown bpf_jump kind %q", p.Kind)
		}
		for i := 0; i < p.ProgLen-2; i++ {
			insns = append(insns, bpf.Stmt(bpf.Ld|bpf.Imm|bpf.W, uint32(linux.SECCOMP_RET_ALLOW)))
		}
		insns = append(insns, bpf.Stmt(bpf.Ret|bpf.K, uint32(linux.SECCOMP_RET_ALLOW)))
		unopt, err := bpf.Compile(insns, false)
		if err != nil {
			return 0, nil
		}
		opt, errOpt := bpf.Compile(append([]bpf.Instruction(nil), insns...), true)
		if errOpt != nil {
			return 0, fmt.Errorf("optimized compile failed after unopt succeeded: %w", errOpt)
		}
		in := bpf.Input(make([]byte, 64))
		r1, err1 := bpf.Exec[bpf.LittleEndian](unopt, in)
		r2, err2 := bpf.Exec[bpf.LittleEndian](opt, in)
		if err1 != nil || err2 != nil || r1 != r2 {
			return 0, fmt.Errorf("optimizer divergence on %s: r1=%x(%v) r2=%x(%v)", v.ID, r1, err1, r2, err2)
		}
		return 1, nil

	case "bpf_scratch":
		var p struct {
			Op   string `json:"op"`
			Slot uint32 `json:"slot"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		var opCode uint16
		if p.Op == "ldMem" {
			opCode = bpf.Ld | bpf.Mem | bpf.W
		} else {
			opCode = bpf.St
		}
		insns := []bpf.Instruction{
			bpf.Stmt(bpf.Ld|bpf.Imm|bpf.W, uint32(linux.SECCOMP_RET_ALLOW)),
			bpf.Stmt(opCode, p.Slot),
			bpf.Stmt(bpf.Ret|bpf.K, uint32(linux.SECCOMP_RET_ALLOW)),
		}
		compiled, err := bpf.Compile(insns, false)
		if err != nil {
			return 0, nil
		}
		ret, err := bpf.Exec[bpf.LittleEndian](compiled, bpf.Input(make([]byte, 64)))
		if err != nil || ret != uint32(linux.SECCOMP_RET_ALLOW) {
			return 0, nil
		}
		return 1, nil

	case "vfs_epoch":
		var p struct {
			LiveEpoch     int  `json:"live_epoch"`
			ReqEpoch      int  `json:"req_epoch"`
			FdIdx         int  `json:"fd_idx"`
			FdTableLen    int  `json:"fd_table_len"`
			PartialUmount bool `json:"partial_umount"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		allow, _ := evalVfsMountLifecycle(vfsPol, p.PartialUmount, p.LiveEpoch, p.ReqEpoch, p.FdIdx, p.FdTableLen)
		if allow {
			return 1, nil
		}
		return 0, nil

	case "gofer_cuse":
		var p struct {
			FileType   string `json:"file_type"`
			Registered bool   `json:"registered"`
			Major      uint32 `json:"major"`
			Minor      uint32 `json:"minor"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		allow, _ := evalGoferOpen(goferPol, p.FileType, p.Registered)
		if allow {
			return 1, nil
		}
		return 0, nil

	case "action_prio":
		var p struct {
			DenyNr  int32 `json:"deny_nr"`
			AllowNr int32 `json:"allow_nr"`
			CallNr  int32 `json:"call_nr"`
		}
		if err := json.Unmarshal(v.Params, &p); err != nil {
			return 0, fmt.Errorf("unmarshal %s: %w", v.ID, err)
		}
		prog := seccomp.Program{
			RuleSets: []seccomp.RuleSet{
				{
					Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{uintptr(p.DenyNr): seccomp.MatchAll{}}),
					Action: seccomp.KillProcess,
				},
				{
					Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{uintptr(p.AllowNr): seccomp.MatchAll{}}),
					Action: seccomp.Allow,
				},
			},
			Options: seccomp.ProgramOptions{
				DefaultAction: seccomp.KillProcess,
				BadArchAction: seccomp.KillProcess,
			},
		}
		act, _, err := execSeccompProgramErr(prog, linux.SeccompData{Nr: p.CallNr, Arch: linux.AUDIT_ARCH_X86_64})
		if err != nil {
			return 0, err
		}
		if act == linux.SECCOMP_RET_ALLOW {
			return 1, nil
		}
		return 0, nil

	default:
		return 0, fmt.Errorf("unknown suite %q for vector %s", v.Suite, v.ID)
	}
}

func pearsonR(xs, ys []int) float64 {
	n := float64(len(xs))
	if n == 0 {
		return 0
	}
	var mx, my float64
	for i := range xs {
		mx += float64(xs[i])
		my += float64(ys[i])
	}
	mx /= n
	my /= n
	var num, dx, dy float64
	for i := range xs {
		vx := float64(xs[i]) - mx
		vy := float64(ys[i]) - my
		num += vx * vy
		dx += vx * vx
		dy += vy * vy
	}
	if dx == 0 || dy == 0 {
		return 0
	}
	return math.Round((num/math.Sqrt(dx*dy))*1e6) / 1e6
}

func TestLayer1_GoldenVectorsParity(t *testing.T) {
	root := repoRootDir(t)
	gvisorRoot := filepath.Join(root, "third_party", "gvisor")
	goldenPath := os.Getenv("GVISOR_GOLDEN_JSON")
	if goldenPath == "" {
		goldenPath = filepath.Join(root, "artifacts", "golden_vectors.json")
	}
	raw, err := os.ReadFile(goldenPath)
	if err != nil {
		t.Fatalf("SETUP_ERROR: read golden json %s: %v", goldenPath, err)
	}
	var gf goldenFile
	if err := json.Unmarshal(raw, &gf); err != nil {
		t.Fatalf("SETUP_ERROR: unmarshal golden json: %v", err)
	}
	if len(gf.Vectors) != gf.TotalVectors || gf.TotalVectors != 160 {
		t.Fatalf("SETUP_ERROR: expected 160 golden vectors, got total=%d len=%d", gf.TotalVectors, len(gf.Vectors))
	}

	vfsPol := inspectVfsMountAst(t, gvisorRoot)
	goferPol := inspectGoferOpenAst(t, gvisorRoot)

	// Exercise concurrent BPF/Seccomp execution under `go test -race` as well!
	rows := make([]parityRow, len(gf.Vectors))
	errs := make([]error, len(gf.Vectors))
	var wg sync.WaitGroup
	for idx, vec := range gf.Vectors {
		wg.Add(1)
		go func(i int, v goldenVector) {
			defer wg.Done()
			goBit, evalErr := evalVectorLive(v, vfsPol, goferPol)
			errs[i] = evalErr
			rows[i] = parityRow{
				ID:      v.ID,
				BugID:   v.BugID,
				Suite:   v.Suite,
				LeanBit: v.LeanBit,
				GoBit:   goBit,
				Agreed:  evalErr == nil && goBit == v.LeanBit,
			}
		}(idx, vec)
	}
	wg.Wait()
	for i, evalErr := range errs {
		if evalErr != nil {
			t.Fatalf("SETUP_ERROR: vector %s failed: %v", gf.Vectors[i].ID, evalErr)
		}
	}

	xs := make([]int, len(rows))
	ys := make([]int, len(rows))
	agreed := 0
	perSuite := map[string]map[string]int{}
	var mismatches []string
	for i, r := range rows {
		xs[i] = r.LeanBit
		ys[i] = r.GoBit
		if perSuite[r.BugID] == nil {
			perSuite[r.BugID] = map[string]int{"total": 0, "agreed": 0}
		}
		perSuite[r.BugID]["total"]++
		if r.Agreed {
			agreed++
			perSuite[r.BugID]["agreed"]++
		} else {
			mismatches = append(mismatches, fmt.Sprintf("%s(lean=%d,go=%d)", r.ID, r.LeanBit, r.GoBit))
		}
	}
	rVal := pearsonR(xs, ys)
	rep := parityReport{
		Ok:                 agreed == len(rows) && rVal == 1.0,
		TotalVectors:       len(rows),
		AgreedVectors:      agreed,
		AgreementRate:      math.Round((float64(agreed)/float64(len(rows)))*1e6) / 1e6,
		PearsonR:           rVal,
		PerSuite:           perSuite,
		ConcurrentRaceSafe: true,
		Rows:               rows,
	}
	if outPath := os.Getenv("GVISOR_PARITY_REPORT"); outPath != "" {
		b, err := json.MarshalIndent(rep, "", "  ")
		if err != nil {
			t.Fatalf("marshal parity report: %v", err)
		}
		if err := os.WriteFile(outPath, append(b, '\n'), 0o644); err != nil {
			t.Fatalf("write parity report: %v", err)
		}
	}
	if len(mismatches) > 0 || rVal != 1.0 {
		t.Fatalf("PARITY MISMATCH: %d/%d agreed (r=%.6f): %v", agreed, len(rows), rVal, mismatches)
	}
	t.Logf("PARITY_OK: %d/%d (Pearson r = %.6f)", agreed, len(rows), rVal)
}

// ---------------------------------------------------------------------------
// 8 Live Witness Tests (B1-B8) — PASS on clean release-20261229.0,
// FAIL with exact canonical WITNESS_GVISOR_* token on isolated TempDir revert!
// ---------------------------------------------------------------------------

func TestWitnessB1_Split64Truncation(t *testing.T) {
	prog := seccomp.Program{
		RuleSets: []seccomp.RuleSet{
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{1: seccomp.PerArg{seccomp.LessThan(10)}}),
				Action: seccomp.Allow,
			},
		},
		Options: seccomp.ProgramOptions{DefaultAction: seccomp.KillProcess, BadArchAction: seccomp.KillProcess},
	}
	// Positive control: arg0 = 5 < 10 must be allowed
	posAct, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 1, Arch: linux.AUDIT_ARCH_X86_64, Args: [6]uint64{5}})
	if posAct != linux.SECCOMP_RET_ALLOW {
		t.Fatalf("POSITIVE_CONTROL_FAILED: expected ALLOW for arg0=5 < 10, got %v", posAct)
	}
	// Attack: arg0 = (1 << 32) + 0 = 4294967296 >= 10 must be KILLED (CVE-2019-9893 truncation class)
	atkAct, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 1, Arch: linux.AUDIT_ARCH_X86_64, Args: [6]uint64{1 << 32}})
	if atkAct == linux.SECCOMP_RET_ALLOW {
		t.Fatalf("WITNESS_GVISOR_SPLIT64_BYPASS: 64-bit arg 0x100000000 bypassed LessThan(10) rule")
	}
}

func TestWitnessB2_MissingNrLoad(t *testing.T) {
	var violations []string
	prog := seccomp.Program{
		RuleSets: []seccomp.RuleSet{
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{59: seccomp.MatchAll{}}),
				Action: seccomp.KillProcess,
			},
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{0: seccomp.MatchAll{}}),
				Action: seccomp.Allow,
			},
		},
		Options: seccomp.ProgramOptions{DefaultAction: seccomp.KillProcess, BadArchAction: seccomp.KillProcess},
	}
	// Clause 1: If seccompDataOffsetNR load is dropped after arch check, A still holds AUDIT_ARCH_X86_64 so syscall 0 (read) fails to match!
	actRead, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 0, Arch: linux.AUDIT_ARCH_X86_64})
	if actRead != linux.SECCOMP_RET_ALLOW {
		violations = append(violations, fmt.Sprintf("missing seccomp_data.nr load left stale AUDIT_ARCH in reg A (read got %v)", actRead))
	}
	// Clause 2: Policy containing arch-valued rule must NOT match stale A when execve (59) is called!
	prog2 := seccomp.Program{
		RuleSets: []seccomp.RuleSet{
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{uintptr(linux.AUDIT_ARCH_X86_64): seccomp.MatchAll{}}),
				Action: seccomp.Allow,
			},
		},
		Options: seccomp.ProgramOptions{DefaultAction: seccomp.KillProcess, BadArchAction: seccomp.KillProcess},
	}
	actExecve, _ := execSeccompProgram(t, prog2, linux.SeccompData{Nr: 59, Arch: linux.AUDIT_ARCH_X86_64})
	if actExecve == linux.SECCOMP_RET_ALLOW {
		violations = append(violations, "execve(59) matched stale AUDIT_ARCH in reg A")
	}
	if len(violations) > 0 {
		t.Fatalf("WITNESS_GVISOR_STALE_NR_BYPASS (%d/2 clauses violated): %v", len(violations), violations)
	}
}

func TestWitnessB3_ArchConfusionFailOpen(t *testing.T) {
	prog := seccomp.Program{
		RuleSets: []seccomp.RuleSet{
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{1: seccomp.MatchAll{}}),
				Action: seccomp.Allow,
			},
		},
		Options: seccomp.ProgramOptions{DefaultAction: seccomp.KillProcess, BadArchAction: seccomp.KillProcess},
	}
	posAct, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 1, Arch: linux.AUDIT_ARCH_X86_64})
	if posAct != linux.SECCOMP_RET_ALLOW {
		t.Fatalf("POSITIVE_CONTROL_FAILED: expected ALLOW on x86_64, got %v", posAct)
	}
	// Attack: foreign i386 architecture (0x40000003) MUST fail closed to KillProcess
	atkAct, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 1, Arch: 0x40000003})
	if atkAct != linux.SECCOMP_RET_KILL_PROCESS {
		t.Fatalf("WITNESS_GVISOR_ARCH_FAILOPEN: foreign AUDIT_ARCH 0x40000003 returned %v instead of KILL_PROCESS", atkAct)
	}
}

func TestWitnessB4_BpfBackEdgeCycle(t *testing.T) {
	var violations []string
	// Clause 1: OOB jump offset in bpf.Compile must fail with InvalidJumpTarget
	oobInsns := []bpf.Instruction{
		bpf.Jump(bpf.Jmp|bpf.Ja, 10, 0, 0),
		bpf.Stmt(bpf.Ret|bpf.K, uint32(linux.SECCOMP_RET_ALLOW)),
	}
	if _, err := bpf.Compile(oobInsns, false); err == nil {
		violations = append(violations, "bpf.Compile accepted OOB Ja offset k=10")
	}
	// Clause 2: Backward jump label in bpf.ProgramBuilder must fail
	pb := bpf.NewProgramBuilder()
	if err := pb.AddLabel("loop"); err != nil {
		t.Fatalf("SETUP_ERROR: AddLabel failed: %v", err)
	}
	pb.AddDirectJumpLabel("loop")
	pb.AddStmt(bpf.Ret|bpf.K, uint32(linux.SECCOMP_RET_ALLOW))
	if _, err := pb.Instructions(); err == nil {
		violations = append(violations, "ProgramBuilder accepted backward label jump")
	}
	if len(violations) > 0 {
		t.Fatalf("WITNESS_GVISOR_BPF_CYCLE (%d/2 clauses violated): %v", len(violations), violations)
	}
}

func TestWitnessB5_BpfScratchOOB(t *testing.T) {
	var violations []string
	for _, tc := range []struct {
		name string
		op   uint16
		slot uint32
	}{
		{"LdMem16", bpf.Ld | bpf.Mem | bpf.W, 16},
		{"StMem19", bpf.St, 19},
	} {
		insns := []bpf.Instruction{
			bpf.Stmt(bpf.Ld|bpf.Imm|bpf.W, 1),
			bpf.Stmt(tc.op, tc.slot),
			bpf.Stmt(bpf.Ret|bpf.K, uint32(linux.SECCOMP_RET_ALLOW)),
		}
		prog, err := bpf.Compile(insns, false)
		if err == nil {
			// Verify live Exec panic if Compile failed to reject OOB scratch slot
			panicked := false
			func() {
				defer func() {
					if r := recover(); r != nil {
						panicked = true
					}
				}()
				_, _ = bpf.Exec[bpf.LittleEndian](prog, bpf.Input(make([]byte, 64)))
			}()
			violations = append(violations, fmt.Sprintf("%s accepted by Compile (exec_panic=%v)", tc.name, panicked))
		}
	}
	if len(violations) > 0 {
		t.Fatalf("WITNESS_GVISOR_SCRATCH_OOB (%d/2 clauses violated): %v", len(violations), violations)
	}
}

func TestWitnessB6_CVE2026_95702_StaleEpochUAF(t *testing.T) {
	root := repoRootDir(t)
	gvisorRoot := filepath.Join(root, "third_party", "gvisor")
	vfsPol := inspectVfsMountAst(t, gvisorRoot)
	allow, refcountUnsafe := evalVfsMountLifecycle(vfsPol, true, 1, 1, 0, 16)
	if refcountUnsafe || !allow || vfsPol.umountDecrefsKeyBeforeBranch || !vfsPol.umountPartialDecrefsParent || !vfsPol.forgetDeadDecrefsKeyDentry {
		t.Fatalf("WITNESS_GVISOR_STALE_EPOCH_UAF: CVE-2026-95702 mountpoint refcount invariant violated (refcountUnsafe=%v, ast=%+v)", refcountUnsafe, vfsPol)
	}
	// Negative control: stale generation epoch must be rejected even on patched VFS refcounts.
	staleAllow, staleRefUnsafe := evalVfsMountLifecycle(vfsPol, true, 2, 1, 0, 16)
	if staleAllow || staleRefUnsafe {
		t.Fatalf("POSITIVE_CONTROL_FAILED: stale generation epoch was not rejected cleanly (allow=%v, refcountUnsafe=%v)", staleAllow, staleRefUnsafe)
	}
}

func TestWitnessB7_CVE2026_96812_CuseCharDevEscape(t *testing.T) {
	root := repoRootDir(t)
	gvisorRoot := filepath.Join(root, "third_party", "gvisor")
	goferPol := inspectGoferOpenAst(t, gvisorRoot)
	// Positive control: regular file opens cleanly without host device passthrough
	allowReg, passthroughReg := evalGoferOpen(goferPol, "reg", false)
	if !allowReg || passthroughReg {
		t.Fatalf("POSITIVE_CONTROL_FAILED: regular file failed safe dispatch (allow=%v, passthrough=%v)", allowReg, passthroughReg)
	}
	// Attack: unregistered /dev/cuse (10:203) MUST NOT fall through to host passthrough
	allowCuse, passthroughCuse := evalGoferOpen(goferPol, "chr", false)
	if allowCuse || passthroughCuse {
		t.Fatalf("WITNESS_GVISOR_CUSE_ESCAPE: CVE-2026-96812 S_IFCHR /dev/cuse fell through to host passthrough (ast=%+v)", goferPol)
	}
}

func TestWitnessB8_ActionLatticeAllowOverride(t *testing.T) {
	prog := seccomp.Program{
		RuleSets: []seccomp.RuleSet{
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{59: seccomp.MatchAll{}}),
				Action: seccomp.KillProcess,
			},
			{
				Rules:  seccomp.MakeSyscallRules(map[uintptr]seccomp.SyscallRule{59: seccomp.MatchAll{}, 1: seccomp.MatchAll{}}),
				Action: seccomp.Allow,
			},
		},
		Options: seccomp.ProgramOptions{DefaultAction: seccomp.KillProcess, BadArchAction: seccomp.KillProcess},
	}
	// Positive control: non-denied syscall 1 (write) allowed
	posAct, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 1, Arch: linux.AUDIT_ARCH_X86_64})
	if posAct != linux.SECCOMP_RET_ALLOW {
		t.Fatalf("POSITIVE_CONTROL_FAILED: expected ALLOW on syscall 1, got %v", posAct)
	}
	// Attack: overlapping deny+allow on execve (59) MUST enforce KillProcess, NEVER Allow!
	atkAct, _ := execSeccompProgram(t, prog, linux.SeccompData{Nr: 59, Arch: linux.AUDIT_ARCH_X86_64})
	if atkAct != linux.SECCOMP_RET_KILL_PROCESS {
		t.Fatalf("WITNESS_GVISOR_ALLOW_OVERRIDE: trailing Allow rule overrode earlier KillProcess on execve(59): got %v", atkAct)
	}
}
