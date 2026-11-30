"""Extract name dependencies (no proof terms) from stock con-ron-pins/2.

    python gen_pin_names.py path/to/kernel/pins_text.rs > src/nat_pin_names.tsv

Use UTF-8 redirection. The output is vendored so ordinary builds need only rustc.
"""
import re
import sys
from pathlib import Path

OPS = ("Nat.div", "Nat.mod", "Nat.gcd", "Nat.land", "Nat.lor", "Nat.xor",
       "Nat.shiftLeft", "Nat.shiftRight")


def pin_names(source):
    names, expressions, masks = {}, {}, {}
    for line in source.splitlines():
        if not line.startswith(("E ", "N ", "S ")):
            continue
        fields = line.split()
        if fields[0] == "N":
            index = int(fields[1])
            if fields[2] == "a":
                names[index] = ""
                continue
            parent = names[int(fields[3])]
            label = re.sub(r"\\([0-9a-f]+);", lambda m: chr(int(m[1], 16)), fields[-1])
            names[index] = (parent + "." if parent else "") + label
        elif fields[0] == "E":
            tag = fields[2]
            if tag not in {"b", "v", "s", "c", "a", "l", "f", "t", "n", "g", "p"}:
                raise ValueError("unrecognized pin expression " + tag)
            args = list(map(int, fields[3:])) if tag != "g" else []
            name = names[args[0]] if tag in ("c", "p") else None
            if tag in ("a", "l", "f", "t"):
                children = args
            elif tag in ("p", "v"):
                children = args[-1:]
            else:
                children = []
            expressions[int(fields[1])] = name, children
        else:
            data = iter(map(int, fields[3:]))
            roots = [[next(data)] for _ in OPS]
            for work in roots:
                for _ in range(next(data)):
                    work.append(next(data))
            for bit, work in enumerate(roots):
                footprint = {OPS[bit]}
                for _ in range(next(data)):
                    footprint.add(names[next(data)])
                    work.append(next(data))
                seen = set()
                while work:
                    row = work.pop()
                    if row in seen:
                        continue
                    seen.add(row)
                    name, children = expressions[row]
                    if name is not None:
                        footprint.add(name)
                    work.extend(children)
                for name in footprint:
                    masks[name] = masks.get(name, 0) | (1 << bit)
            if list(data):
                raise ValueError("unexpected pin variant trailer")
    if not all(op in masks for op in OPS):
        raise ValueError("incomplete pin source")
    return "".join(f"{mask}\t{name}\n" for name, mask in sorted(masks.items()))


if __name__ == "__main__":
    sys.stdout.buffer.write(pin_names(Path(sys.argv[1]).read_text("utf-8")).encode("utf-8"))

