"""Print a dependency order. Compile only when --lean-dir is explicitly supplied."""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TOP = ROOT / "goldbach-chen-39ed"
TOOLS = ROOT / "tools"
ORDINARY = TOOLS / "audit39public/ordinary39"
PROFILES = {
    "published": [ROOT / "public/7246" / f for f in
                  ("ChenHitsLogarithmic.lean", "ChenRightWindowReduction.lean")],
    "transfer": [ROOT / "extensions/ChenWindowTransfer.lean"],
    "log-two": [TOP / "ChenRightWindowLogTwo.lean"],
    "near": [TOP / "ChenNearRightStandalone.lean"],
    "bounded": [TOP / "Chen39PowerPositive.lean"],
    "inventory": [TOP / "Chen39RightInventoryGrowth.lean"],
    "five": [TOOLS / "Chen39FivePrimeCover.lean"],
    "ordinary": [ORDINARY / "Review39Ordinary.lean", ORDINARY / "Review39Window.lean"],
}
SEARCH = [ORDINARY, TOP, TOOLS, TOP / "fast-sol", TOP / "normal-sol",
          ROOT / "third_party/linear-sieve", ROOT / "public/7246"]
UPSTREAM = ("Mathlib", "Conjectures", "Lean", "Init", "Batteries", "Std", "Main")


def plan(profile):
    order = {}
    pending = set()
    external = set()

    def visit(path):
        if path.stem in order:
            if order[path.stem] != path:
                raise ValueError(f"two paths for {path.stem}")
            return
        if path.stem in pending:
            raise ValueError(f"import cycle at {path}")
        pending.add(path.stem)
        for module in re.findall(r"^(?:public )?import[ \t]+([\w.]+)",
                                 path.read_text(encoding="utf-8-sig"), re.M):
            if module.split(".")[0] in UPSTREAM:
                external.add(module)
                continue
            relative = module.replace(".", "/") + ".lean"
            match = next((d / relative for d in SEARCH if (d / relative).is_file()), None)
            if match is None:
                raise FileNotFoundError(f"{path} imports {module}")
            visit(match)
        pending.remove(path.stem)
        order[path.stem] = path

    for entry in PROFILES[profile]:
        visit(entry)
    return list(order.values()), sorted(external)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("profile", choices=PROFILES)
    p.add_argument("--lean-dir", type=Path, help="Build in the prepared upstream Lean project")
    args = p.parse_args()
    files, external = plan(args.profile)
    print("Upstream imports:")
    for module in external:
        print(" ", module)
    print("Local order:")
    for f in files:
        print(" ", f.relative_to(ROOT).as_posix())
    if args.lean_dir is None:
        return
    project = args.lean_dir.resolve(strict=True)
    if not (project / "lean-toolchain").is_file():
        raise SystemExit("Expected the prepared upstream lean/ directory")
    # Invoke Lean once per module. Never share generated objects between profiles.
    with tempfile.TemporaryDirectory(prefix="chen39-") as temp:
        env = os.environ.copy()
        env["LEAN_PATH"] = temp + os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else temp
        for f in files:
            subprocess.run(["lake", "env", "lean", "-R", str(f.parent),
                            "-o", str(Path(temp) / (f.stem + ".olean")), str(f)],
                           cwd=project, env=env, check=True)


if __name__ == "__main__":
    main()

