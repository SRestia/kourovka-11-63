"""Rebuild both presentations and check that the audit and negative control work."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
os.chdir(root)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)

def run(args, expect_success=True):
    name = "python" if args[0] == sys.executable else args[0]
    print("$", " ".join([name, *args[1:]]), flush=True)
    result = subprocess.run(args, capture_output=True, encoding="utf-8", errors="replace")
    output = (result.stdout + result.stderr).strip()
    print(output)
    if (result.returncode == 0) != expect_success:
        raise SystemExit(f"Unexpected exit status {result.returncode}")
    return output

print("Platform:", platform.system(), platform.machine())
run(["git", "rev-parse", "HEAD"])
run(["lake", "env", "lean", "--version"])
pin = next(p["rev"] for p in json.loads(Path("lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib")
if run(["git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD"]) != pin:
    raise SystemExit("mathlib checkout does not match the manifest")
for line in Path("SHA256SUMS.txt").read_text().splitlines():
    expected, path = line.split(" *", 1)
    if hashlib.sha256(Path(path).read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Checksum mismatch: {path}")
print("All listed checksums match.")
run(["lake", "build"])
audit = run(["lake", "env", "lean", "tools/Audit.lean"])
axioms = "[propext, Classical.choice, Quot.sound]"
for decl in ("answer", "answer'", "answer_of_mulEquiv", "answer'_of_mulEquiv", "core", "reduction"):
    if f"'Moldavanskii1163.{decl}' depends on axioms: {axioms}" not in " ".join(audit.split()):
        raise SystemExit(f"Unexpected axiom audit for {decl}")
negative = run(["lake", "env", "lean", "tools/NegativeControl.lean"], expect_success=False)
if "type mismatch" not in negative.lower() or "Moldavanskii1163.answer'" not in negative or "OriginalQuestion" not in negative:
    raise SystemExit("Negative control failed for an unexpected reason")
run([sys.executable, "standalone/build.py", "--check"])
single = run(["lake", "env", "lean", "-DwarningAsError=true", "standalone/Moldavanskii11_63.lean"])
for decl in ("answer", "answer'"):
    if f"'Moldavanskii1163.{decl}' depends on axioms: {axioms}" not in " ".join(single.split()):
        raise SystemExit(f"Unexpected standalone axiom audit for {decl}")
print("All verification steps passed.")
