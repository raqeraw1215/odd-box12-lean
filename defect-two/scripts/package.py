"""Create a portable, self-checking copy of the verified project."""
from pathlib import Path
from hashlib import sha256
import re
from zipfile import ZipFile, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
NAME = "odd-box12-defect-two"
FILES = [".gitattributes", ".gitignore", "README.md", "PRIOR_ART.md",
         "lean-toolchain", "lakefile.toml", "lake-manifest.json",
         "BoxTwo.lean", "Audit.lean", "paper/BoxTwo.tex", "output/pdf/BoxTwo.pdf",
         "checks/generate.py", "checks/verify_small.py",
         "scripts/package.py", "scripts/Replay.lean", "scripts/verify.py",
         "scripts/windows-fonts.conf", "logs/sources.sha256", "logs/build.log",
         "logs/axioms.log", "logs/kernel.log", "logs/latex.log", "logs/small.log"]


def main():
    paths = [ROOT / name for name in FILES]
    paths.extend((ROOT / "BoxTwo").glob("*.lean"))
    data = {}
    for path in sorted(paths):
        if not path.resolve().is_relative_to(ROOT) or path.is_symlink():
            raise ValueError(path)
        data[path.relative_to(ROOT).as_posix()] = path.read_bytes()

    verified = set()
    for record in data["logs/sources.sha256"].decode().splitlines():
        digest, name = record.split("  ")
        if sha256(data[name]).hexdigest() != digest:
            raise ValueError("Source changed after verification: " + name)
        verified.add(name)
    for name in data:
        if name.endswith(".lean") and name not in verified:
            raise ValueError("Unverified Lean file " + name)
    requirements = {"build.log": "Build completed successfully",
                    "kernel.log": "Kernel replay succeeded",
                    "axioms.log": "All 4 dependency checks passed",
                    "latex.log": "Running xdvipdfmx"}
    for filename, marker in requirements.items():
        log = data["logs/" + filename].decode("utf-8-sig")
        codes = re.findall(r"^Exit (?:status: |code )(-?\d+)", log, re.M)
        if not codes or set(codes) != {"0"} or marker not in log:
            raise ValueError("Check " + filename)
    if "The nine-point example matches the construction." not in data["logs/small.log"].decode():
        raise ValueError("Check the small cases")
    for file, blob in data.items():
        if file.endswith(".md"):
            for link in re.findall(r"\]\(([^)]+)\)", blob.decode("utf8")):
                if link.startswith(("http:", "https:", "#")):
                    continue
                target = (ROOT / file).parent / link.split("#", 1)[0]
                if target.resolve().relative_to(ROOT).as_posix() not in data:
                    raise ValueError("Missing local link " + file + " -> " + link)

    data["SHA256SUMS"] = "".join(sha256(blob).hexdigest()+"  "+name+"\n"
                                 for name,blob in data.items()).encode()
    (ROOT / "SHA256SUMS").write_bytes(data["SHA256SUMS"])
    out = ROOT / "output" / (NAME + ".zip")
    with ZipFile(out, "w", compression=ZIP_DEFLATED, compresslevel=9) as z:
        for name, blob in data.items():
            z.writestr(NAME+"/"+name, blob)
    with ZipFile(out) as z:
        if z.testzip() is not None or len(z.namelist()) != len(data):
            raise ValueError("Archive integrity error")
        for name, blob in data.items():
            if z.read(NAME+"/"+name) != blob:
                raise ValueError(name)
    digest = sha256(out.read_bytes()).hexdigest()
    out.with_suffix(".zip.sha256").write_text(digest+"  "+out.name+"\n", encoding="ascii")
    print("Verified", len(data), "entries in", out)
    print("SHA-256", digest)


if __name__ == "__main__":
    main()
