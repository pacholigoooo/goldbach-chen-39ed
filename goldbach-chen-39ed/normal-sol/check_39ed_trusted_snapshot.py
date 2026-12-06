"""Read candidate declaration types from the pinned 39ed audit snapshot."""

import argparse
import re
import subprocess
from pathlib import Path


REVISION = "d32e2e18154abcd2ae2fa69e52d9fcfd05cf2fd6"
BASE = "767c5506c9f1f444f15febeaa72b4c5cf7ebdb44"
ROOTS = (
    "lean/Conjectures",
    "lean/Migrated/lsernau/grh-lean/grh_show_term/src",
)
NAMED = {
    "AdmissibleLongPrimePowerConvolution", "BinaryShiftExceptionUnion",
    "ChenCoprimeShiftProducts", "ChenForcedThree", "ChenOppositeShifts",
    "ChenPairAdmissibleShifts", "ChenPrescribedProgressions",
    "CofactorTwoLinearSieve", "Cut7b96dda1d95004bda32283b1",
    "Cutd59d597b9ec86b317d49e4d8", "FiniteCollarSignedBudget",
    "FinitePairedWheelSiftedSupport", "FixedOffsetEndpointCount",
    "GoldbachTwinsDensityOne", "RatiosConditionalEndpoint",
    "RatiosUniformPrimePairs", "RoughWindowPrimeExtraction",
    "SelbergTwinG1Lower", "SiftedCorrelation", "UnconditionalShort",
    "WheelMarginalCounterexample", "WindowBridge", "WindowExtraction",
}
DECLARATION = re.compile(
    r"^(?:@\[[^\n]+\][ \t]*)?(?:(?:private|protected|noncomputable)\s+)*"
    r"(theorem|lemma|axiom|def|abbrev)\s+([^\s(:{]+)", re.MULTILINE
)
STATUS = r"(?:Nat\.Prime|\.Prime\b|\bIsChen\b|\bchen\b|\bch\b|vonMangoldt|Λ|primeFactorsList)"
PLUS_SIX = r"\+\s*\(?\s*6\b"
SIX = re.compile(rf"{STATUS}[^:=;]{{0,90}}{PLUS_SIX}|{PLUS_SIX}[^:=;]{{0,55}}{STATUS}")
SUBTRACTION_SIX = re.compile(r"\w+\s*-\s*\w+\s*=\s*\(?\s*6\b|\b6\s*=\s*\w+\s*-\s*\w+")
GAP_NAME = re.compile(r"sexyprime|polignac|gap[_-]?six|fixed[_-]?(gap|spacing)", re.I)
LIFT30 = re.compile(r"(?:30\s*\*\s*\w+|\w+\s*\*\s*30)\s*\+\s*\(?\s*(?:17|23|29)\b")
LIFT6 = re.compile(r"(?:6\s*\*\s*\w+|\w+\s*\*\s*6)\s*\+\s*\(?\s*5\b")
CORRELATION = re.compile(
    r"(?:vonMangoldt|Λ)\s+(\w+)(?:\s*:[^()]+)?\s*\)?\s*\*\s*\(?\s*"
    r"(?:ArithmeticFunction\.)?(?:vonMangoldt|Λ)\s*"
    r"\(\s*\1\s*\+\s*\(?\s*[^\W\d_]\w*", re.I
)
SHIFTED_PRIME = re.compile(
    r"(?:Nat\.Prime|IsChen)\s*\(\s*(\w+)\s*\+\s*[^\W\d_]\w*\s*\)|"
    r"\(\s*(\w+)\s*\+\s*[^\W\d_]\w*\s*\)\.Prime\b"
)
AFFINE_BASE = r"((?:6|30)\s*\*\s*\w+|\w+\s*\*\s*(?:6|30))"
AFFINE_PRIME = re.compile(
    rf"(?:Nat\.Prime|IsChen)\s*\(\s*{AFFINE_BASE}\s*\+\s*(\d+)\s*\)|"
    rf"\(\s*{AFFINE_BASE}\s*\+\s*(\d+)\s*\)\.Prime\b"
)


def git(repository, *args, allow_empty=False):
    result = subprocess.run(
        ["git", "-C", str(repository), *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace", check=False,
    )
    if result.returncode and not (allow_empty and result.returncode == 1):
        raise SystemExit(result.stderr.strip() or f"git {args[0]} exited {result.returncode}")
    return result.stdout


def sources(repository, paths):
    command = ["git", "-C", str(repository), "cat-file", "--batch"]
    with subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as process:
        for path in paths:
            process.stdin.write(f"{REVISION}:{path}\n".encode("utf-8"))
            process.stdin.flush()
            header = process.stdout.readline().split()
            if len(header) != 3 or header[1] != b"blob":
                raise SystemExit(f"could not read pinned source {path}: {header}")
            size = int(header[2])
            content = process.stdout.read(size)
            if len(content) != size or process.stdout.read(1) != b"\n":
                raise SystemExit(f"incomplete pinned source {path}")
            yield path, content.decode("utf-8")
        process.stdin.close()
        if process.wait():
            raise SystemExit("git cat-file --batch failed")


def declarations(source):
    starts = list(DECLARATION.finditer(source))
    start_line = 1
    previous_start = 0
    for index, start in enumerate(starts):
        start_line += source.count("\n", previous_start, start.start())
        previous_start = start.start()
        end = starts[index + 1].start() if index + 1 < len(starts) else len(source)
        block = source[start.start():end]
        proof = re.search(r":=\s*by\b", block)
        if proof is None:
            proof = re.search(r":=\s*(?!fun\b|if\b|by\b)[^\s]+\s*(?:\n|$)", block)
        if proof is not None:
            block = block[:proof.start()]
        if len(block) > 6200:
            continue
        yield start_line, start.group(1), start.group(2), " ".join(block.split())


def variable_prime_pair(header):
    for shifted in SHIFTED_PRIME.finditer(header):
        base = re.escape(shifted.group(1) or shifted.group(2))
        if re.search(rf"(?:Nat\.Prime|IsChen)\s+{base}\b|(?<!\w){base}\.Prime\b", header):
            return True
    return False


def affine_prime_pair(header):
    offsets = {}
    for match in AFFINE_PRIME.finditer(header):
        term = match.group(1) or match.group(3)
        offset = int(match.group(2) or match.group(4))
        base = tuple(sorted(part.strip() for part in term.split("*")))
        offsets.setdefault(base, set()).add(offset)
    return any(offset + 6 in form for form in offsets.values() for offset in form)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--types", action="store_true")
    args = parser.parse_args()
    repo = args.repository
    git(repo, "cat-file", "-e", REVISION + "^{commit}")
    before = set(git(repo, "ls-tree", "-r", "--name-only", BASE, "--", *ROOTS).splitlines())
    paths = {p for p in git(repo, "ls-tree", "-r", "--name-only", REVISION, "--", *ROOTS)
             .splitlines() if p.endswith(".lean")}
    added = paths - before
    query = (r"[+][[:space:]]*[(]?[[:space:]]*6([^0-9]|$)|"
             r"[-][[:space:]]*[[:alnum:]_]+[[:space:]]*=[[:space:]]*[(]?[[:space:]]*6([^0-9]|$)|"
             r"polignac|sexy[[:space:]_-]*prime|fixed[[:space:]_-]*(gap|spacing)|"
             r"30[[:space:]]*[*][^+]{1,36}[+][[:space:]]*[(]?[[:space:]]*(17|23|29)([^0-9]|$)|"
             r"([*][[:space:]]*30)[[:space:]]*[+][[:space:]]*[(]?[[:space:]]*(17|23|29)([^0-9]|$)|"
             r"(vonMangoldt|Λ|Nat[.]Prime|IsChen)[[:space:]]*[(][^)]{0,35}[+][[:space:]]*[[:alpha:]]|"
             r"[(][^)]{0,35}[+][[:space:]]*[[:alpha:]][[:alnum:]_]*[[:space:]]*[)][.]Prime|"
             r"[(][^)]{0,35}([*][[:space:]]*(6|30)|(6|30)[[:space:]]*[*])"
             r"[^)]{0,30}[+][[:space:]]*[[:digit:]]+")
    matches = git(repo, "grep", "-l", "-i", "-E", query, REVISION, "--", *ROOTS, allow_empty=True)
    candidates = {line.split(":", 1)[1] for line in matches.splitlines()} & paths
    named = {path for path in paths if Path(path).stem in NAMED}
    print(f"{REVISION} {len(paths)} Lean sources, {len(added)} new since {BASE[:12]}")
    print(f"{len(candidates)} text candidates; {len(named)} targeted source files")
    groups = {
        "fixed difference syntax": [],
        "lifted triples": [],
        "variable prime or Chen pair": [],
        "variable shifted correlation": [],
    }
    for path, source in sources(repo, sorted(candidates | named | added)):
        for line, command, name, header in declarations(source):
            entry = (path, line, command, name, header)
            if (SIX.search(header) or GAP_NAME.search(name) or affine_prime_pair(header)
                    or (SUBTRACTION_SIX.search(header) and re.search(STATUS, header))):
                groups["fixed difference syntax"].append(entry)
            if LIFT30.search(header) and LIFT6.search(header) and re.search(STATUS, header):
                groups["lifted triples"].append(entry)
            if variable_prime_pair(header):
                groups["variable prime or Chen pair"].append(entry)
            if CORRELATION.search(header):
                groups["variable shifted correlation"].append(entry)
    for label, entries in groups.items():
        print(f"\n{label}: {len(entries)} declarations")
        for path, line, command, name, header in entries:
            print(f"{'new ' if path in added else ''}{path}:{line} {command} {name}")
            if args.types:
                print(f"  {header}")
    print("\nManually selected source files:")
    for path in sorted(named):
        print(f"  {path}")
    print("\nThe syntax scan nominates candidates. Check complete types and proofs before interpreting a match.")


if __name__ == "__main__":
    main()
