#!/usr/bin/env python3
"""Anti-Goodhart Dual-TCB & Literal-Aware Go/Lean/Python-AST Trust-Boundary Auditor."""

from __future__ import annotations

import argparse
import ast
import hashlib
import io
import json
import pathlib
import re
import sys
import tempfile
import tokenize

_REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from scripts.run_go_witness import classify_go_test_output

VENDOR_CANON_REL = "lean/Vendor/ConstellationCoreSingle.lean"
TIER1_REL = "lean/GvisorCodeCert/Spec/SecuritySpec.lean"

LEAN_FORBIDDEN_RE = re.compile(
    r"\b(?:sorry|sorryAx|admit|native_decide|grind|unsafe|partial)\b"
    r"|@\[[^\]]*\b(?:implemented_by|extern)\b"
    r"|debug\.skipKernelTC"
)
LEAN_AXIOM_DECL_RE = re.compile(r"\baxiom\b")
LEAN_THEOREM_DECL_RE = re.compile(
    r"(?:^|\n)\s*(?:@\[[^\]]*\]\s*)*(?:(private)\s+|(?:protected|local)\s+)*(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)"
)

GO_LINKNAME_RE = re.compile(r"//go:linkname\b")
FORBIDDEN_GO_IMPORTS = {"unsafe", "C"}
FORBIDDEN_PY_CALLS = {"eval", "exec", "__import__"}
FORBIDDEN_PY_MODULES = {"ctypes", "_ctypes"}
FORBIDDEN_PY_ATTRS = {
    ("os", "system"),
    ("os", "popen"),
    ("pickle", "loads"),
    ("pickle", "load"),
    ("pickle", "Unpickler"),
    ("importlib", "import_module"),
}
FORBIDDEN_PY_GETATTR_NAMES = {
    "eval",
    "exec",
    "__import__",
    "system",
    "popen",
    "loads",
    "load",
    "Unpickler",
    "import_module",
}
SUBPROCESS_EXEC_FUNCS = {"run", "Popen", "call", "check_call", "check_output"}


def unquote_go_interpreted(inner: str) -> str:
    """Decode Go interpreted string escapes (\\xHH, \\uHHHH, \\UHHHHHHHH, octal \\ooo) so escaped imports cannot evade scans."""
    out: list[str] = []
    i = 0
    n = len(inner)
    while i < n:
        c = inner[i]
        if c != "\\" or i + 1 >= n:
            out.append(c)
            i += 1
            continue
        nxt = inner[i + 1]
        if nxt == "x" and i + 3 < n:
            try:
                out.append(chr(int(inner[i + 2 : i + 4], 16)))
                i += 4
                continue
            except ValueError:
                pass
        if nxt == "u" and i + 5 < n:
            try:
                out.append(chr(int(inner[i + 2 : i + 6], 16)))
                i += 6
                continue
            except ValueError:
                pass
        if nxt == "U" and i + 9 < n:
            try:
                out.append(chr(int(inner[i + 2 : i + 10], 16)))
                i += 10
                continue
            except ValueError:
                pass
        if "0" <= nxt <= "7" and i + 3 < n and all("0" <= ch <= "7" for ch in inner[i + 1 : i + 4]):
            out.append(chr(int(inner[i + 1 : i + 4], 8)))
            i += 4
            continue
        esc_map = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "'": "'"}
        out.append(esc_map.get(nxt, nxt))
        i += 2
    return "".join(out)


def strip_go_comments(src: str) -> tuple[str, list[str]]:
    """Strip Go // and /* */ comments while tracking "...", `...`, and '...' literals."""
    out: list[str] = []
    directives: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = src[i]
                out.append(c)
                if c == "\\" and i + 1 < n:
                    out.append(src[i + 1])
                    i += 2
                    continue
                i += 1
                if c == '"':
                    break
            continue
        if ch == "`":
            out.append(ch)
            i += 1
            while i < n:
                c = src[i]
                out.append(c)
                i += 1
                if c == "`":
                    break
            continue
        if ch == "'":
            out.append(ch)
            i += 1
            while i < n:
                c = src[i]
                out.append(c)
                if c == "\\" and i + 1 < n:
                    out.append(src[i + 1])
                    i += 2
                    continue
                i += 1
                if c == "'":
                    break
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            start = i
            while i < n and src[i] != "\n":
                i += 1
            comment = src[start:i]
            if comment.startswith("//go:"):
                directives.append(comment)
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                if src[i] == "\n":
                    out.append("\n")
                i += 1
            i = min(n, i + 2)
            continue
        out.append(ch)
        i += 1
    return "".join(out), directives


def tokenize_go_and_directives(src: str) -> tuple[list[tuple[str, str]], list[str]]:
    """Lex Go source tracking interpreted escapes, raw backticks, runes, // and /* */ comments."""
    tokens: list[tuple[str, str]] = []
    directives: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "/":
            start = i
            while i < n and src[i] != "\n":
                i += 1
            comment = src[start:i]
            if comment.startswith("//go:"):
                directives.append(comment)
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                i += 1
            i = min(n, i + 2)
            continue
        if ch == '"':
            i += 1
            start = i
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == '"':
                    break
                i += 1
            raw_inner = src[start:i]
            i = min(n, i + 1)
            tokens.append(("STRING", unquote_go_interpreted(raw_inner)))
            continue
        if ch == "`":
            i += 1
            start = i
            while i < n and src[i] != "`":
                i += 1
            tokens.append(("STRING", src[start:i]))
            i = min(n, i + 1)
            continue
        if ch == "'":
            i += 1
            start = i
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    i += 2
                    continue
                if c == "'":
                    break
                i += 1
            tokens.append(("RUNE", src[start:i]))
            i = min(n, i + 1)
            continue
        if ch.isalpha() or ch == "_":
            start = i
            while i < n and (src[i].isalnum() or src[i] == "_"):
                i += 1
            tokens.append(("IDENT", src[start:i]))
            continue
        tokens.append(("PUNCT", ch))
        i += 1
    return tokens, directives


def scan_go_forbidden(src: str) -> list[str]:
    """Scan Go source for forbidden 'unsafe', 'C' (cgo) imports (escaped, compact, or backtick) and //go:linkname."""
    tokens, directives = tokenize_go_and_directives(src)
    violations: list[str] = []
    for d in directives:
        if GO_LINKNAME_RE.search(d):
            violations.append(f"forbidden_go_directive:{d.strip()}")
    idx = 0
    total = len(tokens)
    while idx < total:
        kind, val = tokens[idx]
        if kind == "IDENT" and val == "import":
            j = idx + 1
            if j < total and tokens[j] == ("PUNCT", "("):
                j += 1
                while j < total and tokens[j] != ("PUNCT", ")"):
                    if tokens[j][0] == "STRING" and tokens[j][1] in FORBIDDEN_GO_IMPORTS:
                        violations.append(f"forbidden_go_import:{tokens[j][1]}")
                    j += 1
                idx = j + 1
                continue
            if j < total and (tokens[j][0] == "IDENT" or tokens[j] == ("PUNCT", ".")):
                j += 1
            if j < total and tokens[j][0] == "STRING" and tokens[j][1] in FORBIDDEN_GO_IMPORTS:
                violations.append(f"forbidden_go_import:{tokens[j][1]}")
            idx = j + 1
            continue
        idx += 1
    return violations


def strip_lean_comments_and_strings(src: str, preserve_strings: bool = False) -> str:
    """
    Strip Lean -- and nested /- ... -/ comments while handling:
      - French-quoted identifiers «...»
      - Raw strings r#*"..."#*
      - Interpolated strings <ident>!"..." (e.g., s!"...", m!"...", f!"...") preserving nested {...} code
      - Single-line char literals '...' (respecting primed identifiers like s')
      - Name literals ``Name / `Name
    """
    out: list[str] = []
    i = 0
    n = len(src)
    in_interp_str = False
    interp_brace_stack: list[int] = []
    cur_brace_depth = 0

    while i < n:
        ch = src[i]
        if in_interp_str:
            if ch == "\\" and i + 1 < n:
                if preserve_strings:
                    out.append(ch)
                    out.append(src[i + 1])
                i += 2
                continue
            if ch == "{":
                in_interp_str = False
                interp_brace_stack.append(cur_brace_depth)
                cur_brace_depth = 1
                out.append("{" if preserve_strings else " ")
                i += 1
                continue
            if ch == '"':
                in_interp_str = False
                out.append('"' if preserve_strings else " ")
            elif ch == "\n":
                out.append("\n")
            elif preserve_strings:
                out.append(ch)
            i += 1
            continue

        if cur_brace_depth > 0:
            if ch == "{":
                cur_brace_depth += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                cur_brace_depth -= 1
                if cur_brace_depth == 0:
                    cur_brace_depth = interp_brace_stack.pop() if interp_brace_stack else 0
                    in_interp_str = True
                    out.append("}" if preserve_strings else " ")
                else:
                    out.append(ch)
                i += 1
                continue

        # French-quoted identifier «...» — inspect inner text against forbidden Lean tokens before redacting
        if ch == "\u00ab":
            start = i
            i += 1
            while i < n and src[i] != "\u00bb":
                i += 1
            end_inner = i
            i = min(n, i + 1)
            seg = src[start:i]
            if preserve_strings:
                out.append(seg)
            else:
                inner = src[start + 1 : end_inner]
                if LEAN_FORBIDDEN_RE.search(inner) or LEAN_AXIOM_DECL_RE.search(inner):
                    out.append(f" {inner} ")
                else:
                    out.append("\n" * inner.count("\n") + " _id_ ")
            continue

        # Raw string r#*"..."#*
        if ch == "r" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                j += 1
                close_seq = '"' + ("#" * hashes)
                end_pos = src.find(close_seq, j)
                if end_pos == -1:
                    end_pos = n
                    next_i = n
                else:
                    next_i = end_pos + len(close_seq)
                seg = src[i:next_i]
                if preserve_strings:
                    out.append(seg)
                else:
                    out.append("\n" * seg.count("\n") + '""')
                i = next_i
                continue

        # Interpolated string opener: <ident>!"..." or <ident>! "..." (s!", m!", f!", etc.)
        if ch.isalpha() or ch == "_":
            if i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'"):
                j = i
                while j < n and (src[j].isalnum() or src[j] in "_'"):
                    j += 1
                if j < n and src[j] == "!":
                    k = j + 1
                    while k < n and src[k] in (" ", "\t"):
                        k += 1
                    if k < n and src[k] == '"':
                        in_interp_str = True
                        out.append(src[i : k + 1] if preserve_strings else " ")
                        i = k + 1
                        continue

        # Lean single-line char literal (only when not preceded by ident char)
        if ch == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'")):
            end_idx = -1
            if i + 2 < n and src[i + 1] not in ("\\", "\n", "'") and src[i + 2] == "'":
                end_idx = i + 3
            elif i + 3 < n and src[i + 1] == "\\" and src[i + 2] != "\n" and src[i + 3] == "'":
                end_idx = i + 4
            if end_idx != -1:
                out.append(src[i:end_idx] if preserve_strings else "''")
                i = end_idx
                continue

        # Lean backtick Name literals (`Name or ``Name)
        if ch == "`" and i + 1 < n and (src[i + 1].isalpha() or src[i + 1] in ("_", "`")):
            j = i + 1
            if j < n and src[j] == "`":
                j += 1
            if j < n and (src[j].isalpha() or src[j] == "_"):
                while j < n and (src[j].isalnum() or src[j] in ("_", ".", "'")):
                    j += 1
                out.append(src[i:j] if preserve_strings else " _name_ ")
                i = j
                continue

        # Standard string literal "..."
        if ch == '"':
            out.append(ch if preserve_strings else '""')
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    if preserve_strings:
                        out.append(c)
                        out.append(src[i + 1])
                    i += 2
                    continue
                if preserve_strings:
                    out.append(c)
                elif c == "\n":
                    out.append("\n")
                i += 1
                if c == '"':
                    break
            continue

        # Line comment --
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue

        # Nested block comment /- ... -/
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and src[i] == "/" and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif i + 1 < n and src[i] == "-" and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if src[i] == "\n":
                        out.append("\n")
                    i += 1
            continue

        out.append(ch)
        i += 1
    return "".join(out)


def scan_lean_forbidden(src: str) -> list[str]:
    stripped = strip_lean_comments_and_strings(src, preserve_strings=False)
    violations: list[str] = []
    for m in LEAN_FORBIDDEN_RE.finditer(stripped):
        violations.append(f"forbidden_lean_token:{m.group(0)}")
    for _ in LEAN_AXIOM_DECL_RE.finditer(stripped):
        violations.append("forbidden_lean_axiom_decl")
    return violations


def scan_python_forbidden(src: str) -> list[str]:
    """Zero-exemption AST scanner with fixed-point alias propagation (ESC-02 hardened)."""
    violations: list[str] = []
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return ["python_syntax_error"]

    mod_aliases: dict[str, str] = {"builtins": "builtins", "__builtins__": "builtins"}
    fn_aliases: dict[str, str] = {c: c for c in FORBIDDEN_PY_CALLS}
    getattr_aliases: set[str] = {"getattr"}
    vars_aliases: set[str] = {"vars"}
    dict_aliases: dict[str, str] = {"__builtins__": "builtins"}
    subprocess_fn_aliases: set[str] = set()
    unsafe_kwargs_dicts: set[str] = set()

    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".", 1)[0]
                if root_mod in FORBIDDEN_PY_MODULES:
                    violations.append(f"forbidden_python_import:{root_mod}")
                mod_aliases[alias.asname or alias.name] = alias.name
        elif isinstance(node, ast.ImportFrom) and node.module:
            root_mod = node.module.split(".", 1)[0]
            if root_mod in FORBIDDEN_PY_MODULES:
                violations.append(f"forbidden_python_import:{root_mod}")
            for alias in node.names:
                if alias.name == "*":
                    if root_mod in ("os", "pickle", "builtins", "importlib", "ctypes", "_ctypes", "subprocess"):
                        violations.append(f"forbidden_python_star_import:{node.module}")
                    continue
                target_name = alias.asname or alias.name
                if (node.module, alias.name) in FORBIDDEN_PY_ATTRS or (
                    node.module == "builtins" and alias.name in FORBIDDEN_PY_CALLS
                ):
                    fn_aliases[target_name] = f"{node.module}.{alias.name}"
                elif node.module == "builtins" and alias.name == "getattr":
                    getattr_aliases.add(target_name)
                elif node.module == "builtins" and alias.name == "vars":
                    vars_aliases.add(target_name)
                elif node.module == "subprocess" and alias.name in SUBPROCESS_EXEC_FUNCS:
                    subprocess_fn_aliases.add(target_name)

    def is_getattr_expr(expr: ast.AST) -> bool:
        if isinstance(expr, ast.Name) and expr.id in getattr_aliases:
            return True
        if isinstance(expr, ast.Attribute) and isinstance(expr.value, ast.Name):
            return mod_aliases.get(expr.value.id, expr.value.id) == "builtins" and expr.attr == "getattr"
        return False

    def is_vars_expr(expr: ast.AST) -> bool:
        if isinstance(expr, ast.Name) and expr.id in vars_aliases:
            return True
        if isinstance(expr, ast.Attribute) and isinstance(expr.value, ast.Name):
            return mod_aliases.get(expr.value.id, expr.value.id) == "builtins" and expr.attr == "vars"
        return False

    def resolve_dict_mod(expr: ast.AST) -> str | None:
        if isinstance(expr, ast.Name) and expr.id in dict_aliases:
            return dict_aliases[expr.id]
        if isinstance(expr, ast.Attribute) and expr.attr == "__dict__" and isinstance(expr.value, ast.Name):
            mod = mod_aliases.get(expr.value.id, expr.value.id)
            if mod in ("builtins", "os", "pickle", "importlib"):
                return mod
        if isinstance(expr, ast.Call) and is_vars_expr(expr.func) and len(expr.args) == 1:
            arg0 = expr.args[0]
            if isinstance(arg0, ast.Name):
                mod = mod_aliases.get(arg0.id, arg0.id)
                if mod in ("builtins", "os", "pickle", "importlib"):
                    return mod
        return None

    def is_forbidden_for_mod(mod: str, attr: str) -> bool:
        return (mod, attr) in FORBIDDEN_PY_ATTRS or (mod == "builtins" and attr in FORBIDDEN_PY_CALLS)

    def dict_has_nonfalse_shell(expr: ast.Dict) -> bool:
        for dk, dv in zip(expr.keys, expr.values):
            if isinstance(dk, ast.Constant) and dk.value == "shell":
                if not (isinstance(dv, ast.Constant) and dv.value is False):
                    return True
        return False

    def is_subprocess_call(func: ast.AST) -> bool:
        if isinstance(func, ast.Name) and func.id in subprocess_fn_aliases:
            return True
        if isinstance(func, ast.Attribute) and isinstance(func.value, ast.Name):
            mod = mod_aliases.get(func.value.id, func.value.id)
            if mod == "subprocess" and func.attr in SUBPROCESS_EXEC_FUNCS:
                return True
        return False

    def resolve_expr(expr: ast.AST) -> str | None:
        if isinstance(expr, ast.Name):
            if expr.id in fn_aliases:
                return fn_aliases[expr.id]
            return None
        if isinstance(expr, ast.Attribute) and isinstance(expr.value, ast.Name):
            mod = mod_aliases.get(expr.value.id, expr.value.id)
            if is_forbidden_for_mod(mod, expr.attr):
                return f"{mod}.{expr.attr}"
        if isinstance(expr, ast.Subscript):
            dmod = resolve_dict_mod(expr.value)
            if dmod and isinstance(expr.slice, ast.Constant) and isinstance(expr.slice.value, str):
                if is_forbidden_for_mod(dmod, expr.slice.value):
                    return f"{dmod}.{expr.slice.value}"
        if isinstance(expr, ast.Call):
            if isinstance(expr.func, ast.Attribute) and expr.func.attr == "get" and len(expr.args) >= 1:
                dmod = resolve_dict_mod(expr.func.value)
                if dmod and isinstance(expr.args[0], ast.Constant) and isinstance(expr.args[0].value, str):
                    if is_forbidden_for_mod(dmod, expr.args[0].value):
                        return f"{dmod}.{expr.args[0].value}"
            if is_getattr_expr(expr.func) and len(expr.args) >= 2:
                if isinstance(expr.args[1], ast.Constant) and isinstance(expr.args[1].value, str):
                    if expr.args[1].value in FORBIDDEN_PY_GETATTR_NAMES:
                        return f"getattr.{expr.args[1].value}"
        return None

    # Fixed-point propagation over Assign & AnnAssign (multi-hop aliases, tuple unpacking, getattr/vars/dict aliases)
    for _ in range(8):
        changed = False
        for node in ast.walk(tree):
            pairs: list[tuple[ast.AST, ast.AST]] = []
            if isinstance(node, ast.Assign):
                for tgt in node.targets:
                    pairs.append((tgt, node.value))
            elif isinstance(node, ast.AnnAssign) and node.value is not None:
                pairs.append((node.target, node.value))
            for tgt, val in pairs:
                if isinstance(tgt, ast.Name):
                    if isinstance(val, ast.Name) and val.id in mod_aliases and tgt.id not in mod_aliases:
                        mod_aliases[tgt.id] = mod_aliases[val.id]
                        changed = True
                    if is_getattr_expr(val) and tgt.id not in getattr_aliases:
                        getattr_aliases.add(tgt.id)
                        changed = True
                    if is_vars_expr(val) and tgt.id not in vars_aliases:
                        vars_aliases.add(tgt.id)
                        changed = True
                    if is_subprocess_call(val) and tgt.id not in subprocess_fn_aliases:
                        subprocess_fn_aliases.add(tgt.id)
                        changed = True
                    dmod = resolve_dict_mod(val)
                    if dmod and dict_aliases.get(tgt.id) != dmod:
                        dict_aliases[tgt.id] = dmod
                        changed = True
                    if isinstance(val, ast.Dict) and dict_has_nonfalse_shell(val) and tgt.id not in unsafe_kwargs_dicts:
                        unsafe_kwargs_dicts.add(tgt.id)
                        changed = True
                    elif isinstance(val, ast.Name) and val.id in unsafe_kwargs_dicts and tgt.id not in unsafe_kwargs_dicts:
                        unsafe_kwargs_dicts.add(tgt.id)
                        changed = True
                    res = resolve_expr(val)
                    if res and fn_aliases.get(tgt.id) != res:
                        fn_aliases[tgt.id] = res
                        changed = True
                elif isinstance(tgt, (ast.Tuple, ast.List)) and isinstance(val, (ast.Tuple, ast.List)):
                    for t_el, v_el in zip(tgt.elts, val.elts):
                        if isinstance(t_el, ast.Name):
                            if is_getattr_expr(v_el) and t_el.id not in getattr_aliases:
                                getattr_aliases.add(t_el.id)
                                changed = True
                            if is_vars_expr(v_el) and t_el.id not in vars_aliases:
                                vars_aliases.add(t_el.id)
                                changed = True
                            dmod = resolve_dict_mod(v_el)
                            if dmod and dict_aliases.get(t_el.id) != dmod:
                                dict_aliases[t_el.id] = dmod
                                changed = True
                            res = resolve_expr(v_el)
                            if res and fn_aliases.get(t_el.id) != res:
                                fn_aliases[t_el.id] = res
                                changed = True
        if not changed:
            break

    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        resolved = resolve_expr(node.func)
        if resolved:
            violations.append(f"forbidden_python_call:{resolved}")
        if is_getattr_expr(node.func) and len(node.args) >= 2:
            if isinstance(node.args[1], ast.Constant) and node.args[1].value in FORBIDDEN_PY_GETATTR_NAMES:
                violations.append(f"forbidden_python_getattr:{node.args[1].value}")
        is_subproc = is_subprocess_call(node.func)
        for kw in node.keywords:
            if kw.arg == "shell":
                if not (isinstance(kw.value, ast.Constant) and kw.value.value is False):
                    violations.append("forbidden_python_shell_nonfalse")
            elif kw.arg is None:
                if isinstance(kw.value, ast.Dict):
                    if dict_has_nonfalse_shell(kw.value):
                        violations.append("forbidden_python_shell_kwargs_nonfalse")
                elif isinstance(kw.value, ast.Name) and kw.value.id in unsafe_kwargs_dicts:
                    violations.append("forbidden_python_shell_kwargs_var_nonfalse")
                elif is_subproc:
                    violations.append("forbidden_python_subprocess_dynamic_kwargs")
    return violations


def count_nonempty_lines(text: str) -> int:
    return sum(1 for line in text.splitlines() if line.strip())


def count_python_loc_and_docstrings(src: str) -> tuple[int, int]:
    """Count total non-comment/non-blank Python lines and non-blank triple-quoted docstring lines."""
    total_nonblank_noncomment = 0
    for line in src.splitlines():
        s = line.strip()
        if s and not s.startswith("#"):
            total_nonblank_noncomment += 1

    docstring_lines = 0
    try:
        tokens = list(tokenize.generate_tokens(io.StringIO(src).readline))
        prev_type = tokenize.INDENT
        for tok in tokens:
            if (
                tok.type == tokenize.STRING
                and (tok.string.startswith('"""') or tok.string.startswith("'''"))
                and prev_type in (tokenize.INDENT, tokenize.NEWLINE, tokenize.NL, tokenize.ENCODING, tokenize.DEDENT)
            ):
                docstring_lines += sum(1 for ln in tok.string.splitlines() if ln.strip())
            if tok.type not in (tokenize.NL, tokenize.COMMENT):
                prev_type = tok.type
    except tokenize.TokenError:
        pass
    return total_nonblank_noncomment, docstring_lines


def count_lean_theorems(src: str) -> tuple[int, int]:
    """Return (public_theorems, private_theorems) over comment-and-string-stripped Lean source."""
    stripped = strip_lean_comments_and_strings(src, preserve_strings=False)
    pub = 0
    priv = 0
    for m in LEAN_THEOREM_DECL_RE.finditer(stripped):
        if m.group(1):
            priv += 1
        else:
            pub += 1
    return pub, priv


def audit_boundary(repo_root: pathlib.Path, tier1_max_pct: float = 5.0) -> dict:
    """Compute Anti-Goodhart Dual-TCB (4-strata owned + 5-strata full repo) and zero-unsafe scans."""
    per_file: dict[str, dict] = {}
    violations: list[str] = []

    tier1_loc = 0
    tier2_loc = 0
    disjoint_proof_loc = 0
    safe_host_go_loc = 0
    safe_host_py_loc = 0
    py_docstring_loc = 0
    vendored_canon_loc = 0
    vendored_canon_raw_lines = 0

    project_pub_theorems = 0
    project_priv_theorems = 0
    vendored_pub_theorems = 0
    vendored_priv_theorems = 0

    lean_root = repo_root / "lean"
    if lean_root.is_dir():
        for p in sorted(lean_root.rglob("*.lean")):
            rel = p.relative_to(repo_root).as_posix()
            if "/.lake/" in f"/{rel}" or rel.startswith("lean/neg/"):
                continue
            raw = p.read_text(encoding="utf-8")
            stripped = strip_lean_comments_and_strings(raw, preserve_strings=True)
            loc = count_nonempty_lines(stripped)
            pub_t, priv_t = count_lean_theorems(raw)

            f_viols = scan_lean_forbidden(raw)
            if f_viols:
                violations.extend(f"{rel}:{v}" for v in f_viols)

            if rel == VENDOR_CANON_REL:
                stratum = "stratum_5_vendored_canon"
                vendored_canon_loc += loc
                vendored_canon_raw_lines = len(raw.splitlines())
                vendored_pub_theorems += pub_t
                vendored_priv_theorems += priv_t
            elif rel == TIER1_REL:
                stratum = "stratum_1_tier1_spec"
                tier1_loc += loc
                project_pub_theorems += pub_t
                project_priv_theorems += priv_t
            elif rel.startswith("lean/GvisorCodeCert/Spec/"):
                stratum = "stratum_2_tier2_models"
                tier2_loc += loc
                project_pub_theorems += pub_t
                project_priv_theorems += priv_t
            else:
                stratum = "stratum_3_disjoint_proofs"
                disjoint_proof_loc += loc
                project_pub_theorems += pub_t
                project_priv_theorems += priv_t

            per_file[rel] = {
                "lang": "lean",
                "stratum": stratum,
                "loc": loc,
                "raw_lines": len(raw.splitlines()),
                "public_theorems": pub_t,
                "private_theorems": priv_t,
                "violations": f_viols,
            }

    go_root = repo_root / "go"
    if go_root.is_dir():
        for p in sorted(go_root.rglob("*.go")):
            rel = p.relative_to(repo_root).as_posix()
            raw = p.read_text(encoding="utf-8")
            stripped, _ = strip_go_comments(raw)
            loc = count_nonempty_lines(stripped)
            f_viols = scan_go_forbidden(raw)
            if f_viols:
                violations.extend(f"{rel}:{v}" for v in f_viols)
            safe_host_go_loc += loc
            per_file[rel] = {
                "lang": "go",
                "stratum": "stratum_4_safe_host",
                "loc": loc,
                "raw_lines": len(raw.splitlines()),
                "violations": f_viols,
            }

    for py_dir_name in ("scripts", "tests"):
        py_dir = repo_root / py_dir_name
        if not py_dir.is_dir():
            continue
        for p in sorted(py_dir.rglob("*.py")):
            if "__pycache__" in p.parts:
                continue
            rel = p.relative_to(repo_root).as_posix()
            raw = p.read_text(encoding="utf-8")
            loc, doc_loc = count_python_loc_and_docstrings(raw)
            py_viols = scan_python_forbidden(raw)
            if py_viols:
                violations.extend(f"{rel}:{v}" for v in py_viols)
            safe_host_py_loc += loc
            py_docstring_loc += doc_loc
            per_file[rel] = {
                "lang": "python",
                "stratum": "stratum_4_safe_host",
                "loc": loc,
                "docstring_lines": doc_loc,
                "raw_lines": len(raw.splitlines()),
                "violations": py_viols,
            }

    safe_host_total_loc = safe_host_go_loc + safe_host_py_loc
    verified_lean_loc = tier2_loc + disjoint_proof_loc
    project_owned_total_loc = tier1_loc + tier2_loc + disjoint_proof_loc + safe_host_total_loc
    full_repo_total_loc = project_owned_total_loc + vendored_canon_loc

    tier1_owned_pct = round((100.0 * tier1_loc / project_owned_total_loc), 4) if project_owned_total_loc else 100.0
    tier1_full_pct = round((100.0 * tier1_loc / full_repo_total_loc), 4) if full_repo_total_loc else 100.0
    tier1_gate_pass = (
        (project_owned_total_loc > 0)
        and (20 * tier1_loc <= project_owned_total_loc)
        and (tier1_owned_pct <= tier1_max_pct)
    )

    vendor_pin_ok = True
    vendor_pin_path = repo_root / "artifacts" / "constellation_core_pin.json"
    vendor_file_path = repo_root / VENDOR_CANON_REL
    if vendor_pin_path.is_file() and vendor_file_path.is_file():
        pin = json.loads(vendor_pin_path.read_text(encoding="utf-8"))
        actual_sha = hashlib.sha256(vendor_file_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if actual_sha != pin.get("sha256"):
            vendor_pin_ok = False
            violations.append(f"vendored_canon_sha256_mismatch:{actual_sha}")

    ok = bool(tier1_gate_pass and vendor_pin_ok and len(violations) == 0)

    return {
        "schema_version": "1.0.0",
        "repo_root": ".",
        "ok": ok,
        "anti_goodhart_vendor_excluded": True,
        "tier1_max_pct": tier1_max_pct,
        "tier1_gate_pass": tier1_gate_pass,
        "vendor_pin_ok": vendor_pin_ok,
        "files_scanned": len(per_file),
        "strata_4_project_owned": {
            "tier1_spec_loc": tier1_loc,
            "tier2_model_loc": tier2_loc,
            "disjoint_proof_lean_loc": disjoint_proof_loc,
            "verified_lean_loc": verified_lean_loc,
            "safe_host_loc": safe_host_total_loc,
            "safe_host_go_loc": safe_host_go_loc,
            "safe_host_python_loc": safe_host_py_loc,
            "project_owned_total_loc": project_owned_total_loc,
            "tier1_owned_pct": tier1_owned_pct,
            "partition_sum_exact": (tier1_loc + tier2_loc + disjoint_proof_loc + safe_host_total_loc)
            == project_owned_total_loc,
        },
        "strata_5_full_repo": {
            "project_owned_total_loc": project_owned_total_loc,
            "stratum_5_vendored_canon_loc": vendored_canon_loc,
            "stratum_5_vendored_canon_raw_lines": vendored_canon_raw_lines,
            "full_repo_total_loc": full_repo_total_loc,
            "tier1_full_pct_informational": tier1_full_pct,
        },
        "rc_bridge_components": {
            "lean_owned_plus_vendor_loc": tier1_loc + tier2_loc + disjoint_proof_loc + vendored_canon_loc,
            "go_safe_host_loc": safe_host_go_loc,
            "python_total_loc": safe_host_py_loc,
            "python_docstring_lines": py_docstring_loc,
            "python_code_excluding_docstrings": safe_host_py_loc - py_docstring_loc,
        },
        "theorems": {
            "project_owned_public": project_pub_theorems,
            "project_owned_private": project_priv_theorems,
            "project_owned_total": project_pub_theorems + project_priv_theorems,
            "vendored_canon_public": vendored_pub_theorems,
            "vendored_canon_private": vendored_priv_theorems,
            "vendored_canon_total": vendored_pub_theorems + vendored_priv_theorems,
            "repo_pos_theorems_total": project_pub_theorems
            + project_priv_theorems
            + vendored_pub_theorems
            + vendored_priv_theorems,
        },
        "violations": violations,
        "per_file": per_file,
    }


def classify_reintro_verdict(rc_clean: int, rc_mut: int, token_matched: bool, is_bf: bool) -> str:
    if rc_clean != 0:
        return "FAIL_CLEAN_BASELINE"
    if is_bf:
        return "FAIL_COMPILE_ERROR_MIRAGE"
    if rc_mut == 0:
        return "FAIL_SILENT_PASS_MIRAGE"
    if not token_matched:
        return "FAIL_MISSING_WITNESS_TOKEN"
    return "PASS_BUG_CAUGHT"


def run_self_test() -> dict:
    """Hard-negative falsification tests proving Go/Lean/Python-AST lexers and Anti-Goodhart gates fail closed."""
    checks: dict[str, bool] = {}

    go_slash_star = 'package p\nconst s = "/* not a comment"\nimport "unsafe"\nvar _ = unsafe.Pointer(nil)\n'
    checks["reject_unsafe_after_slash_star_string_literal"] = any("unsafe" in v for v in scan_go_forbidden(go_slash_star))

    compact_samples = [
        'package p\nimport"unsafe"\n',
        'package p\nimport("C")\n',
        "package p\nimport `unsafe`\n",
        "package p\nimport (`C`)\n",
        "package p\n//go:linkname foo runtime.foo\nfunc foo()\n",
    ]
    checks["reject_compact_go_unsafe_and_cgo_import"] = all(len(scan_go_forbidden(s)) > 0 for s in compact_samples)

    escaped_samples = [
        'package p\nimport "\\x75nsafe"\n',
        'package p\nimport "\\u0075nsafe"\n',
        'package p\nimport "\\x43"\n',
    ]
    checks["reject_go_escaped_unsafe_and_cgo_import"] = all(len(scan_go_forbidden(s)) > 0 for s in escaped_samples)

    go_clean = 'package p\n// unsafe comment\nconst msg = "import \\"unsafe\\" inside string"\nconst raw = `/* backtick */ import "C"`\n'
    checks["accept_clean_go_with_comment_and_string_mentions"] = len(scan_go_forbidden(go_clean)) == 0

    rc, out, is_bf = classify_go_test_output(
        1,
        "# gvisor.dev/gvisor/pkg/seccomp\n./seccomp.go:10: undefined: foo\nWITNESS_GVISOR_SPLIT64_BYPASS\nFAIL\t[build failed]\n",
    )
    checks["reject_compile_error_mirage"] = (
        rc == 2
        and is_bf
        and "COMPILE_ERROR_NOT_WITNESS" in out
        and "WITNESS_GVISOR_SPLIT64_BYPASS" not in out
    )

    checks["reject_silent_pass_mirage"] = (
        classify_reintro_verdict(rc_clean=0, rc_mut=0, token_matched=False, is_bf=False)
        == "FAIL_SILENT_PASS_MIRAGE"
    )

    checks["reject_lean_sorry_after_dash_dash_string_literal"] = (
        len(scan_lean_forbidden('def bad : String := "https://example.com -- not a comment" ++ sorry\n')) > 0
    )
    checks["reject_lean_sorry_after_quote_char_literal"] = (
        len(scan_lean_forbidden("def c : Char := '\"'\ndef bad : Nat := sorry\n")) > 0
    )
    checks["reject_lean_hole_after_primed_ident"] = (
        len(scan_lean_forbidden("theorem foo (s s' : Nat) : s = s := rfl\ntheorem evil : False := sorry\n")) > 0
    )
    checks["reject_lean_sorry_in_string_interpolation"] = (
        len(scan_lean_forbidden('def bad : String := s!"val = {sorry}"\n')) == 1
        and len(scan_lean_forbidden('def bad2 : String := s!"a {s!"b {sorry}"}"\n')) == 1
        and len(scan_lean_forbidden('def bad3 := f!"hi {(sorry : Nat)}"\n')) == 1
        and len(scan_lean_forbidden('def ok1 : String := s!"a \\{sorry}"\n')) == 0
        and len(scan_lean_forbidden('def ok2 : String := "val = {sorry}"\n')) == 0
    )
    checks["reject_lean_french_quote_and_inline_axiom"] = (
        len(scan_lean_forbidden('def \u00ab"\u00bb : Nat := 0\ndef bad : Nat := sorry\n')) > 0
        and len(scan_lean_forbidden("namespace X axiom badAx : False\n")) > 0
        and len(scan_lean_forbidden("def \u00absorryAx\u00bb := 1\n")) > 0
        and len(scan_lean_forbidden("def \u00absorry\u00bb := 1\n")) > 0
    )

    py_evasions = [
        'x = "eval(1)"\ny = eval("1+1")\n',
        'from os import system as run_cmd\nrun_cmd("id")\n',
        'import builtins as b\na = b.eval\nc = a\nc("1")\n',
        'import builtins\nf = builtins.__dict__["exec"]\nf("pass")\n',
        'import builtins\nf = builtins.__dict__.get("eval")\nf("1")\n',
        'import builtins\nd = vars(builtins)\nd["eval"]("1")\n',
        '__builtins__["exec"]("pass")\n',
        'import builtins\ng = getattr\nf = g(builtins, "eval")\nf("1")\n',
        'import pickle\npickle.load(open("x", "rb"))\n',
        'from pickle import Unpickler\nUnpickler(None)\n',
        'import os, ctypes\n',
        'import _ctypes\n',
        'from importlib import import_module\nimport_module("os")\n',
        'import subprocess\nsubprocess.run("ls", shell=True)\n',
        'import subprocess\nopts = {"shell": True}\nsubprocess.run("ls", **opts)\n',
        'import subprocess\ndef f(opts):\n    subprocess.run("ls", **opts)\n',
    ]
    checks["reject_python_ast_evasions"] = all(len(scan_python_forbidden(s)) > 0 for s in py_evasions)

    with tempfile.TemporaryDirectory(prefix="gvisor_codecert_ag_") as td:
        tmp = pathlib.Path(td)
        (tmp / "lean" / "GvisorCodeCert" / "Spec").mkdir(parents=True)
        (tmp / "lean" / "GvisorCodeCert" / "Proofs").mkdir(parents=True)
        (tmp / "lean" / "Vendor").mkdir(parents=True)
        (tmp / "lean" / "GvisorCodeCert" / "Spec" / "SecuritySpec.lean").write_text(
            "\n".join(f"def spec_{i} : Prop := True" for i in range(30)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (tmp / "lean" / "GvisorCodeCert" / "Proofs" / "P.lean").write_text(
            "\n".join(f"theorem th_{i} : True := trivial" for i in range(470)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        (tmp / "lean" / "Vendor" / "ConstellationCoreSingle.lean").write_text(
            "\n".join(f"def v_{i} : Nat := {i}" for i in range(3500)) + "\n",
            encoding="utf-8",
            newline="\n",
        )
        ag_rep = audit_boundary(tmp, tier1_max_pct=5.0)
        checks["anti_goodhart_vendor_excluded"] = (
            not ag_rep["ok"]
            and not ag_rep["tier1_gate_pass"]
            and ag_rep["strata_4_project_owned"]["tier1_owned_pct"] == 6.0
            and ag_rep["strata_5_full_repo"]["tier1_full_pct_informational"] < 5.0
        )

    passed = all(checks.values())
    return {
        "ok": passed,
        "passed": passed,
        "checks_passed": sum(1 for v in checks.values() if v),
        "checks_total": len(checks),
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="GvisorCodeCert Anti-Goodhart Dual-TCB Auditor")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_b = sub.add_parser("boundary", help="Compute Dual-TCB boundary report")
    p_b.add_argument("repo_root", nargs="?", default=".")
    p_b.add_argument("--tier1-max-pct", type=float, default=5.0)
    p_b.add_argument("--write", default="", help="Optional output path (default: stdout only)")
    p_b.add_argument("--pretty", action="store_true")

    p_st = sub.add_parser("self-test", help="Run hard-negative scanner and Anti-Goodhart self-tests")
    p_st.add_argument("--pretty", action="store_true")

    args = parser.parse_args(argv)
    if args.cmd == "self-test":
        res = run_self_test()
        sys.stdout.write(json.dumps(res, indent=2 if args.pretty else None) + "\n")
        return 0 if res["ok"] else 1

    repo_root = pathlib.Path(args.repo_root).resolve()
    rep = audit_boundary(repo_root, tier1_max_pct=args.tier1_max_pct)
    text = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        wp = pathlib.Path(args.write)
        if not wp.is_absolute():
            wp = repo_root / wp
        wp.write_text(text, encoding="utf-8", newline="\n")
    sys.stdout.write(text)
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
