#!/usr/bin/env python3
"""Make a local release archive of the named source tree without Git history."""
import argparse
import hashlib
from io import BytesIO
import os
import re
from pathlib import Path, PurePosixPath
import subprocess
import tarfile
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
os.chdir(root)
slug = "sqg-supercritical-dissipation"
fixed = {
    ".github/workflows/palomar-preflight.yml", "formalization.yaml",
    ".gitignore", "Challenge.lean", "LICENSE", "README.md", "Solution.lean",
    "Spec.lean", "Sqg.lean", "THEOREMS.md", "VERIFICATION.md", "comparator.json",
    "lake-manifest.json", "lakefile.toml", "lean-toolchain",
    "validation/Check.lean", "validation/Extended.lean", "validation/Sheet.lean",
    "scripts/check.py", "scripts/spec.py", "scripts/paper.py", "scripts/bundle.py",
    "paper/main.tex", "output/pdf/" + slug + ".pdf", "dist/" + slug + "-tex.zip",
}
def safe(name):
    p = PurePosixPath(name)
    if p.is_absolute() or ".." in p.parts or str(p) != name:
        return False
    if name in fixed:
        return True
    if len(p.parts) == 2 and p.parts[0] == "paper":
        return p.stem.isidentifier() and p.suffix == ".tex"
    return (p.parts[0] == "Sqg" and all(s.isidentifier() for s in p.parts[1:-1])
            and p.suffix == ".lean" and p.stem.isidentifier())

def source_files(rev):
    checks = subprocess.check_output(["git", "show", rev+":scripts/check.py"], text=True)
    required = set(re.findall(r"validation/[A-Za-z][A-Za-z0-9_]*[.]lean", checks))
    if not required:
        raise ValueError("No independent test files in the verifier")
    fixed.update(required)
    data = subprocess.check_output(["git", "archive", "--format=tar", rev, "--",
                                    *sorted(fixed), "Sqg", "paper"])
    keep = {}
    with tarfile.open(fileobj=BytesIO(data)) as tar:
        for item in tar:
            if item.isdir():
                continue
            if not item.isfile() or not safe(item.name):
                raise ValueError("Unexpected archive member " + item.name)
            if item.name in keep:
                raise ValueError("Duplicate archive member " + item.name)
            keep[item.name] = tar.extractfile(item).read()
    if fixed - set(keep):
        raise ValueError("Missing files " + str(fixed - set(keep)))
    return keep

def pack(keep, out):
    out.parent.mkdir(parents=True, exist_ok=True)
    with ZipFile(out,"w") as z:
        for name, data in sorted(keep.items()):
            item = ZipInfo(slug + "/" + name, (2026,12,26,0,0,0))
            item.external_attr = 0o100644 << 16
            z.writestr(item, data, compress_type=ZIP_DEFLATED)
    with ZipFile(out) as z:
        if z.testzip() or len(z.infolist()) != len(keep):
            raise ValueError("Invalid archive")
        for name, data in keep.items():
            if z.read(slug + "/" + name) != data:
                raise ValueError("Mismatch for " + name)

def compare_proof(keep, directory):
    paths = {name for name in keep if name.endswith(".lean") or name in
             ("comparator.json", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
              "scripts/check.py", "scripts/spec.py")}
    earlier = {str(p.relative_to(directory)) for p in (directory/"Sqg").rglob("*.lean")}
    if earlier != {s for s in paths if s.startswith("Sqg/")}:
        raise ValueError("Different Lean library inventory")
    tests = {str(p.relative_to(directory)) for p in (directory/"validation").glob("*.lean")}
    if tests != {s for s in paths if s.startswith("validation/")}:
        raise ValueError("Different independent test inventory")
    for name in paths:
        if (directory/name).read_bytes() != keep[name]:
            raise ValueError("Unverified change in " + name)
    print("Verified matching proof and test inputs", len(paths))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", default="HEAD")
    parser.add_argument("--compare", type=Path)
    args = parser.parse_args()
    rev = subprocess.check_output(["git", "rev-parse", "--verify",
                                   args.revision + "^{commit}"], text=True).strip()
    keep = source_files(rev)
    if args.compare:
        compare_proof(keep, args.compare)
    out = root / "dist" / (slug + "-lean.zip")
    pack(keep, out)
    print("Packed", len(keep), "files from", rev)
    print(hashlib.sha256(out.read_bytes()).hexdigest(), out.relative_to(root))

