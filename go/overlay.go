package gvisorcodecert

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
)

const abiMarshalShimSrc = `package linux

import "encoding/binary"

const PR_SET_NO_NEW_PRIVS = 38

func (sd *SeccompData) SizeBytes() int { return 64 }

func (sd *SeccompData) MarshalUnsafe(buf []byte) []byte {
	binary.LittleEndian.PutUint32(buf[0:4], uint32(sd.Nr))
	binary.LittleEndian.PutUint32(buf[4:8], sd.Arch)
	binary.LittleEndian.PutUint64(buf[8:16], sd.InstructionPointer)
	for i := 0; i < 6; i++ {
		binary.LittleEndian.PutUint64(buf[16+i*8:24+i*8], sd.Args[i])
	}
	return buf[64:]
}
`

const logShimSrc = `package log

type Level uint32

const (
	Warning Level = iota
	Info
	Debug
)

func IsLogging(Level) bool { return false }
func Infof(string, ...any) {}
func Debugf(string, ...any) {}
func Warningf(string, ...any) {}
`

const timingShimSrc = `package timing

type Timer struct{}

func (t *Timer) Reached(string) {}
`

const seccompSetFilterShimSrc = `package seccomp

import (
	"errors"

	"gvisor.dev/gvisor/pkg/bpf"
)

func SetFilter(instrs []bpf.Instruction) error {
	return errors.New("SetFilter requires live Linux kernel")
}
`

type goOverlay struct {
	Replace map[string]string `json:"Replace"`
}

// BuildGvisorOverlay writes a disposable Go -overlay JSON file in tmpDir that exposes
// unmodified upstream third_party/gvisor/pkg/bpf and pkg/seccomp without Bazel codegen
// or any mutation to third_party/gvisor.
func BuildGvisorOverlay(gvisorRoot, tmpDir string) (string, error) {
	absGv, err := filepath.Abs(gvisorRoot)
	if err != nil {
		return "", err
	}
	shimsDir := filepath.Join(tmpDir, "overlay_shims")
	if err := os.MkdirAll(shimsDir, 0o755); err != nil {
		return "", err
	}
	files := map[string]string{
		"abi_marshal_compat.go": abiMarshalShimSrc,
		"log_compat.go":         logShimSrc,
		"timing_compat.go":      timingShimSrc,
		"seccomp_setfilter.go":  seccompSetFilterShimSrc,
	}
	for name, body := range files {
		if err := os.WriteFile(filepath.Join(shimsDir, name), []byte(body), 0o644); err != nil {
			return "", err
		}
	}

	rep := make(map[string]string)

	// Keep verbatim upstream pkg/abi/linux/{bpf,seccomp,audit}.go; hide unrelated Linux kernel ABI files.
	abiDir := filepath.Join(absGv, "pkg", "abi", "linux")
	abiEntries, err := os.ReadDir(abiDir)
	if err != nil {
		return "", fmt.Errorf("read %s: %w", abiDir, err)
	}
	keepAbi := map[string]bool{"bpf.go": true, "seccomp.go": true, "audit.go": true}
	for _, e := range abiEntries {
		if !e.IsDir() && filepath.Ext(e.Name()) == ".go" && !keepAbi[e.Name()] {
			rep[filepath.Join(abiDir, e.Name())] = ""
		}
	}
	rep[filepath.Join(abiDir, "marshal_compat_overlay.go")] = filepath.Join(shimsDir, "abi_marshal_compat.go")

	// Minimal logger & timer shims for pkg/seccomp (hiding Bazel-templated pkg/sync).
	for _, pair := range []struct {
		subDir  string
		addName string
		shim    string
	}{
		{filepath.Join("pkg", "log"), "log_compat_overlay.go", "log_compat.go"},
		{filepath.Join("pkg", "timing"), "timing_compat_overlay.go", "timing_compat.go"},
	} {
		dir := filepath.Join(absGv, pair.subDir)
		entries, err := os.ReadDir(dir)
		if err != nil {
			return "", fmt.Errorf("read %s: %w", dir, err)
		}
		for _, e := range entries {
			if !e.IsDir() && filepath.Ext(e.Name()) == ".go" {
				rep[filepath.Join(dir, e.Name())] = ""
			}
		}
		rep[filepath.Join(dir, pair.addName)] = filepath.Join(shimsDir, pair.shim)
	}

	// Replace only seccomp_unsafe.go (live Linux kernel prctl/seccomp(2) installer) with offline stub;
	// keep seccomp.go, seccomp_rules.go, seccomp_optimizer.go, seccomp_amd64.go, seccomp_arm64.go 100% verbatim.
	rep[filepath.Join(absGv, "pkg", "seccomp", "seccomp_unsafe.go")] = filepath.Join(shimsDir, "seccomp_setfilter.go")

	ovPath := filepath.Join(tmpDir, "gvisor_overlay.json")
	raw, err := json.MarshalIndent(goOverlay{Replace: rep}, "", "  ")
	if err != nil {
		return "", err
	}
	if err := os.WriteFile(ovPath, raw, 0o644); err != nil {
		return "", err
	}
	return ovPath, nil
}
