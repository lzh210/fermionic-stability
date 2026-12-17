"""Compare two Lean 4.24 exports up to unused numerical binder labels.

Lean expressions bind variables by de Bruijn index. Permit a different
natural-number suffix in a compiler hygiene name only if that name is
referenced solely as a binder label. All expression, declaration, universe
and other name records have to be byte-for-byte identical, in order.
"""
import argparse
from collections import defaultdict
import json
from itertools import zip_longest
from pathlib import Path
import re

from export_audit import require, sha


def compare(left, right):
    def digest(path):
        h = sha(path)
        print(h, path.name, f"({path.stat().st_size} bytes)")
        return h
    if digest(left) == digest(right):
        print("Same SHA-256.")
        return
    changed = {}
    hygiene = set()
    with left.open("rb") as f, right.open("rb") as g:
        for line, (a, b) in enumerate(zip_longest(f, g), 1):
            require(a and b, "unequal line count")
            if b'"str":"_hyg"' in a:
                v = json.loads(a)
                if v.get("str", {}).get("str") == "_hyg":
                    hygiene.add(v["in"])
            if a == b:
                continue
            x, y = json.loads(a), json.loads(b)
            msg = f"non-hygiene difference on line {line}"
            i = x.get("in")
            require(i is not None and i == y.get("in") and i not in changed, msg)
            u, v = x["num"], y["num"]
            require(u["pre"] == v["pre"] and u["pre"] in hygiene, msg)
            require(all(type(t) is int and t >= 0 for t in (u["i"], v["i"])), msg)
            require(a.replace(b'"i":' + str(u["i"]).encode() + b',',
                              b'"i":' + str(v["i"]).encode() + b',') == b, msg)
            changed[i] = (u["i"], v["i"])
    require(changed, "hash difference without name differences")
    # No occurrence as a parent name, universe, declaration name, constant
    # reference, literal, or any other field outside a binder. Even an
    # unrelated use of the same number in an unrecognized field fails.
    hits = defaultdict(list)
    pattern = re.compile(rb"\b(?:" + b"|".join(str(i).encode() for i in changed) + rb")\b")
    with left.open("rb") as f:
        for line, a in enumerate(f, 1):
            if not pattern.search(a):
                continue
            x = json.loads(a)
            if "in" in x:
                x.pop("in")
            elif "ie" in x:
                ie = x.pop("ie")
                for kind in ("lam", "forallE", "letE"):
                    if kind in x and x[kind]["name"] in changed:
                        hits[x[kind].pop("name")].append((kind, ie))
                # These fields refer to expression indices only.
                if set(x) == {"app"} and set(x["app"]) == {"arg", "fn"}:
                    continue
            require(not pattern.search(json.dumps(x).encode()), f"other occurrence on line {line}")
    for i, (a, b) in changed.items():
        require(hits[i], f"name {i} not used")
        print(f"Hygiene name {i} changed from {a} to {b}, binder uses {hits[i]}.")
    print(f"Equality up to {len(changed)} binder labels verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    args = parser.parse_args()
    compare(args.left, args.right)
