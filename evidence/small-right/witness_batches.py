# Export edition. Inputs are sibling data files. The original result tables are read-only.
"""Verify the 579-bit target witnesses in independent, atomic Python batches."""
import argparse
import base64
import hashlib
import math
import sqlite3
import struct
import subprocess
import sys
import zlib
from pathlib import Path

BASE = Path(__file__).resolve().parent
DB = BASE / "witness-replay.sqlite3"
T = 3 * 2**578
PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
RANKS = {"dense": 8, "binary": 4}
ENGINES = ("PARI", "FLINT")
BLOCK = 32


def open_db():
    db = sqlite3.connect(DB, timeout=30)
    db.execute("""CREATE TABLE IF NOT EXISTS witness_tables(
        family TEXT, rank INTEGER, sha TEXT, data BLOB, PRIMARY KEY(family,rank))""")
    db.execute("""CREATE TABLE IF NOT EXISTS witness_checks(
        family TEXT, rank INTEGER, start INTEGER, stop INTEGER, engine TEXT, sha TEXT,
        PRIMARY KEY(family,rank,start,engine))""")
    return db


def targets(family):
    if family == "dense":
        return [T + 24009647587382206106434 + j * 586441906797034854916350
                for j in range(1024)]
    modulus, rows = 1050, [16]
    for p in PRIMES:
        rows = [r + modulus * ((s - r) * pow(modulus, -1, p) % p)
                for s in (-2, -8) for r in rows]
        modulus *= p
    assert modulus == 65413806658350150 and len(set(rows)) == 1024
    return [T + 1 + (r - T - 1) % modulus for r in rows]


def read_table(db, family, rank):
    import csv
    with (BASE/'tables/witness_inputs.csv').open(encoding='utf8',newline='') as f:
        rows = [(int(r['index']),int(r['q']),int(r['s'])) for r in csv.DictReader(f)
                if r['family']==family and int(r['rank'])==rank]
    assert [i for i,_,_ in rows]==list(range(1024))
    return [(q,s) for _,q,s in rows]


def prover(engine):
    if engine == "PARI":
        from cypari import pari

        def factor(n):
            f = pari(n).factor()
            return [(int(f[k, 0]), int(f[k, 1])) for k in range(f.nrows())]
        return lambda n: bool(pari(n).isprime()), factor
    from flint import fmpz
    return lambda n: bool(fmpz(n).is_prime()), lambda n: [(int(p), int(e)) for p, e in fmpz(n).factor()]


def check(family, rank, start, stop, engine):
    if not (0 <= start < stop <= 1024 and 1 <= rank <= RANKS[family]):
        raise ValueError("invalid range")
    with open_db() as db:
        saved = db.execute("SELECT stop,sha FROM witness_checks WHERE family=? AND rank=? AND start=? AND engine=?",
                           (family, rank, start, engine)).fetchone()
        if saved:
            if saved[0] != stop:
                raise ValueError("mismatched saved batch size")
            return
        table = read_table(db, family, rank)
    is_prime, factor = prover(engine)
    ns = targets(family)
    digest = hashlib.sha256()
    for j in range(start, stop):
        n, (q, s) = ns[j], table[j]
        p = n - q
        div, rem = divmod(p + 2, s)
        if rem or (s != 1 and not is_prime(s)):
            raise ValueError(f"invalid left tag at {family}/{rank}/{j}")
        if not all(is_prime(z) for z in (q, q + 6, p, div)):
            raise ValueError(f"nonprime witness at {family}/{rank}/{j}")
        fs = [sorted(factor(z)) for z in (q + 2, q + 8)]
        for z, factors in zip((q + 2, q + 8), fs):
            if (not 1 <= sum(e for _, e in factors) <= 2 or
                    math.prod(a**e for a, e in factors) != z or
                    not all(is_prime(a) for a, _ in factors)):
                raise ValueError(f"false companion at {family}/{rank}/{j}")
        digest.update(f"{j} {n} {q} {s} {p} {div} {fs}\n".encode("ascii"))
    with open_db() as db:
        db.execute("INSERT INTO witness_checks VALUES(?,?,?,?,?,?)",
                   (family, rank, start, stop, engine, digest.hexdigest()))


def verify_inputs():
    with open_db() as db:
        for family, nranks in RANKS.items():
            data = [read_table(db, family, r) for r in range(1, nranks + 1)]
            for j in range(1024):
                ordered = [row[j][0] for row in data]
                if sorted(set(ordered)) != ordered:
                    raise ValueError(f"unordered {family} ranks at {j}")
            print("ORDERED", family, len(data), len(data[0]), max(q for q, _ in data[-1]), flush=True)


def run_batches():
    verify_inputs()
    # First certify three independent small rights on every binary target.
    order = ([("binary", r) for r in (1, 2, 3)] +
             [("dense", r) for r in range(1, 9)] + [("binary", 4)])
    for family, rank in order:
        for start in range(0, 1024, BLOCK):
            stop = min(1024, start + BLOCK)
            with open_db() as db:
                done = dict(db.execute(
                    "SELECT engine,sha FROM witness_checks WHERE family=? AND rank=? AND start=? AND stop=?",
                    (family, rank, start, stop)))
            running = []
            try:
                for engine in ENGINES:
                    if engine not in done:
                        running.append(subprocess.Popen(
                            [sys.executable, "-u", str(__file__), "check", family, str(rank),
                             str(start), str(stop), engine]))
                for job in running:
                    if job.wait() != 0:
                        raise RuntimeError(f"witness worker returned {job.returncode}")
            finally:
                for job in running:
                    if job.poll() is None:
                        job.terminate()
                        job.wait()
            with open_db() as db:
                hashes = list(db.execute(
                    "SELECT sha FROM witness_checks WHERE family=? AND rank=? AND start=? AND stop=?",
                    (family, rank, start, stop)))
            if len(hashes) != 2 or hashes[0] != hashes[1]:
                raise ValueError(f"independent receipts disagree at {family}/{rank}/{start}")
            if stop % 256 == 0:
                print("DUAL_PROOF", family, rank, stop, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    cmds = parser.add_subparsers(dest="action", required=True)
    worker = cmds.add_parser("check")
    worker.add_argument("family", choices=RANKS)
    worker.add_argument("rank", type=int)
    worker.add_argument("start", type=int)
    worker.add_argument("stop", type=int)
    worker.add_argument("engine", choices=ENGINES)
    cmds.add_parser("run")
    cmds.add_parser("order")
    args = parser.parse_args()
    if args.action == "check":
        check(args.family, args.rank, args.start, args.stop, args.engine)
    elif args.action == "order":
        verify_inputs()
    else:
        run_batches()
