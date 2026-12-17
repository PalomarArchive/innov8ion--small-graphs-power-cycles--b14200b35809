#!/usr/bin/env python3
"""Generate untrusted lower-bound labels. Run with --check to compare bytes.

The base, gadget and repair come from Garcia, arXiv:2609.04686v1,
Sections 3–4 and Appendix A. Lean checks the labels against its own graphs.
"""
import argparse
from collections import deque
from pathlib import Path

TARGET = Path(__file__).resolve().parents[1] / "SmallGraphsPowerCycles/Lemmas/Labels.lean"
CHOICES = (1, 0, 1, 2, 3, 4, 5, 6, 7, 2, 9, 10, 11, 4, 13,
           8, 15, 0, 19, 20, 19, 14, 1, 6, 11, 16, 3, 20, 7, 28)


def attachment(x, y):
    if y == CHOICES[x]:
        return 14
    for candidate in ((x + 1) % 30, (x - 1) % 30):
        if candidate != CHOICES[x]:
            return 7 if candidate == y else 0


def graph():
    base = [(i, (i + 1) % 30) for i in range(30)]
    base += [((a + k) % 30, (b + k) % 30) for k in range(0, 30, 6)
             for a, b in [(29, 12), (28, 7), (26, 3)]]
    links = [(15*x + attachment(x, y), 15*y + attachment(y, x)) for x, y in base]
    letters = "uvwabcd"
    local = [(k + letters.index(x), k + letters.index(y)) for k in (0, 7)
             for x, y in "va ab bw cv wd ac cu ud db".split()]
    local += [(1, 8), (2, 14), (14, 9)]
    neighbors = [set() for _ in range(450)]
    for x, y in links + [(i+a, i+b) for i in range(0, 450, 15) for a, b in local]:
        neighbors[x].add(y)
        neighbors[y].add(x)
    assert all(len(n) == 3 for n in neighbors)
    return neighbors, links


def certificate(neighbors, start, end):
    # Truncate distances at 33. Each label fits in six bits.
    distance = [33] * 450
    distance[start] = 0
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in neighbors[x]:
            if {x, y} == {start, end}:
                continue
            if distance[y] > distance[x] + 1:
                distance[y] = distance[x] + 1
                queue.append(y)
    assert distance[end] == 33
    return sum(d << (6*i) for i, d in enumerate(distance))


def render():
    neighbors, links = graph()
    rows = [str(certificate(neighbors, x, y)) for x, y in links]
    return """module

public section
namespace SmallGraphsPowerCycles

/-- Untrusted six-bit distance labels in link order. Regenerate with
`python3 tools/labels.py`. The proof checks all 45 rows. -/
@[expose] def labels : List Nat :=
  [""" + ",\n   ".join(rows) + "]\n\nend SmallGraphsPowerCycles\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = render().encode("utf-8")
    if args.check:
        if TARGET.read_bytes() != data:
            raise SystemExit("Distance labels differ from regenerated output")
    else:
        TARGET.write_bytes(data)
