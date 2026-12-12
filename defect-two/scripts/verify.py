# Adapted from the companion OddBox12 verification script.
"""Verify the Lean project, audit the expanded theorem and replay project declarations."""
from pathlib import Path
from datetime import datetime
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / "logs"


def run(log, *args):
    cmd = " ".join(args)
    print("$", cmd, flush=True)
    result = subprocess.run(args, cwd=ROOT, encoding="utf8", stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    log.write("$ " + cmd + "\n" + result.stdout + f"Exit status: {result.returncode}\n")
    log.flush()
    result.check_returncode()
    return result.stdout


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def verify():
    LOG.mkdir(exist_ok=True)
    names = ["BoxTwo.lean", "Audit.lean", "scripts/Replay.lean"]
    names += [f"BoxTwo/{p.name}" for p in sorted((ROOT / "BoxTwo").glob("*.lean"))]
    pattern = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe)\b")
    for name in names:
        body = (ROOT / name).read_text(encoding="utf8")
        body = re.sub(r"/-.*?-/|--[^\n]*", "", body, flags=re.S)
        check(not pattern.search(body), "Check " + name)
    files = names + ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "scripts/verify.py"]
    hashes = "".join(hashlib.sha256((ROOT / f).read_bytes()).hexdigest() + "  " + f + "\n"
                     for f in sorted(files))
    (LOG / "sources.sha256").write_text(hashes, encoding="ascii", newline="\n")
    with (LOG / "build.log").open("w", encoding="utf8", newline="\n") as log:
        log.write("Start " + datetime.now().astimezone().isoformat() + "\n")
        log.write("Existing .lake/build at start: " + str((ROOT / ".lake/build").exists()) + "\n")
        log.write("Source scan passed.\n" + hashes)
        check("version 4.24.0," in run(log, "lean", "--version"), "Unexpected Lean version")
        run(log, "lake", "--version")
        run(log, "lake", "build")
        lock = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8-sig"))
        for pkg in lock["packages"]:
            path = ".lake/packages/" + pkg["name"]
            sha = run(log, "git", "-C", path, "rev-parse", "HEAD").strip()
            check(sha == pkg["rev"], "Unexpected revision for " + pkg["name"])
            clean = run(log, "git", "-C", path, "status", "--porcelain", "--untracked-files=no")
            check(not clean.strip(), "Tracked changes in " + path)
        log.write("End " + datetime.now().astimezone().isoformat() + "\n")
    with (LOG / "axioms.log").open("w", encoding="utf8", newline="\n") as log:
        out = run(log, "lake", "env", "lean", "Audit.lean")
        audit = (ROOT / "Audit.lean").read_text(encoding="utf8")
        targets = re.findall(r"^#print axioms (\S+)", audit, re.M)
        check("BoxTwo.odd_box12_defect_two" in targets and "expanded_count" in targets,
              "Missing target")
        for target in targets:
            check(f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]" in out,
                  "Unexpected axiom output for " + target)
        log.write(f"All {len(targets)} dependency checks passed.\n")
    with (LOG / "kernel.log").open("w", encoding="utf8", newline="\n") as log:
        out = run(log, "lake", "env", "lean", "--run", "scripts/Replay.lean")
        modules = set(re.findall(r"^replaying (\S+)", out, re.M))
        expected = {name[:-5].replace("/", ".") for name in names if name.startswith("BoxTwo")}
        check(modules == expected and "Kernel replay succeeded" in out, "Incomplete kernel replay")
        log.write("End " + datetime.now().astimezone().isoformat() + "\n")
    print("Build, audit, expanded statement and project kernel replay passed.")


if __name__ == "__main__":
    verify()
