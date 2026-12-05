"""Assemble the Lean modules using only their external import."""
import argparse
from pathlib import Path

root = Path(__file__).resolve().parents[1]
prefix = "Moldavanskii1163."
umbrella = (root / "proof/Moldavanskii1163.lean").read_text(encoding="utf-8")
modules = [line.split(prefix)[1] for line in umbrella.splitlines() if line.startswith("import " + prefix)]
parts = ["import Mathlib\nset_option autoImplicit false\n"]
for module in modules:
    source = (root / "proof" / "Moldavanskii1163" / f"{module}.lean").read_text(encoding="utf-8")
    body = "\n".join(line for line in source.splitlines() if not line.startswith("import ")).strip()
    parts.append(f"\n-- Moldavanskii1163.{module}\nsection\n{body}\nend\n")
parts.append("\n#print axioms Moldavanskii1163.answer\n#print axioms Moldavanskii1163.answer'\n")
assembled = "".join(parts).encode("utf-8")
target = root / "standalone" / "Moldavanskii11_63.lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--check", action="store_true")
if parser.parse_args().check:
    if target.read_bytes() != assembled:
        raise SystemExit("Standalone proof differs from the modular sources.")
    print("Standalone proof matches the modular sources byte for byte.")
else:
    target.write_bytes(assembled)
