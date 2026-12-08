"""AST-level zero-float audit for all exact verification scripts and tests.

Rejects any floating-point literal, float() call, complex literal, or banned
floating-point library import across src/ and tests/.
"""
from __future__ import annotations

import ast
import pathlib
import sys

BANNED_CALLS = {"float", "complex"}
BANNED_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "statistics"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    errors: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            errors.append(f"{path}:{node.lineno}: forbidden numeric literal {node.value!r}")
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in BANNED_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden call {func.id}()")
            elif isinstance(func, ast.Attribute) and func.attr in BANNED_CALLS:
                errors.append(f"{path}:{node.lineno}: forbidden attribute call .{func.attr}()")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_MODULES:
                    errors.append(f"{path}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in BANNED_MODULES:
                errors.append(f"{path}:{node.lineno}: forbidden import from {node.module}")
    return errors


def audit_repository(root: pathlib.Path) -> list[str]:
    targets = sorted(list((root / "src").glob("*.py")) + list((root / "tests").glob("*.py")))
    all_errors: list[str] = []
    for target in targets:
        all_errors.extend(audit_file(target))
    return all_errors


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    errors = audit_repository(root)
    if errors:
        for err in errors:
            print("AUDIT FAIL:", err, file=sys.stderr)
        return 1
    targets = sorted(list((root / "src").glob("*.py")) + list((root / "tests").glob("*.py")))
    print(f"AST ZERO-FLOAT AUDIT PASSED ({len(targets)} Python files audited, 0 violations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
