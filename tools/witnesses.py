#!/usr/bin/env python3
"""Regenerate adjacency and distance hints in Witnesses.lean.

The first witness is an explicit cubic graph obtained by edge switches.
The second uses Exoo's expansion in Garcia, arXiv:2609.04686v1, Remark 4.3.
The Lean proofs check both graphs and every inequality used to prune searches.
"""
import argparse
from pathlib import Path

TARGET = Path(__file__).resolve().parents[1] / 'SmallGraphsPowerCycles/Lemmas/Witnesses.lean'
BEGIN = '-- BEGIN generated witnesses (python3 tools/witnesses.py)\n'
END = '-- END generated witnesses\n'

edges24 = [(2,22),(3,15),(0,16),(10,14),(8,14),(21,7),(23,20),(4,0),(22,9),
           (10,8),(4,17),(1,6),(11,10),(8,17),(2,9),(5,7),(6,18),(21,5),
           (21,12),(3,22),(15,18),(13,19),(19,9),(14,1),(1,18),(12,2),(16,12),
           (3,13),(0,5),(20,19),(11,20),(17,23),(7,6),(4,16),(15,13),(23,11)]

def link(g,x,y):
    assert x != y and y not in g[x]
    g[x].add(y)
    g[y].add(x)

def make24():
    g = [set() for _ in range(24)]
    for x,y in edges24:
        link(g,x,y)
    return g

def make78():
    # Expand vertex zero of the Petersen graph into a triangle 0,10,11
    # facing 1,4,5, then replace every vertex except 0 with H7.
    g = [set() for _ in range(12)]
    for i in range(5):
        link(g, i, (i+1) % 5)
        link(g, i+5, (i+2) % 5 + 5)
        link(g, i, i+5)
    for x,y in [(4,10),(5,11)]:
        g[0].remove(x)
        g[x].remove(0)
        link(g,x,y)
        link(g,y,0)
    link(g,10,11)
    u = [None,0,1,4,9,8,1,5,3,7,4,5]
    G = [set() for _ in range(78)]
    ports = {0:{x:0 for x in g[0]}}
    for i in range(1,12):
        k = 1+7*(i-1)
        for x,y in 'va ab bw cv wd ac cu ud db'.split():
            link(G,k+'uvwabcd'.index(x),k+'uvwabcd'.index(y))
        ports[i] = dict(zip([u[i]]+sorted(g[i]-{u[i]}),range(k,k+3)))
    for x in range(12):
        for y in g[x]:
            if x < y:
                link(G, ports[x][y], ports[y][x])
    return G


def pack(seq, width):
    return sum(x << (width * i) for i, x in enumerate(seq))


def levels(g, root):
    # Truncated distances in the subgraph on vertices >= root.
    d = [17] * len(g)
    d[root] = 0
    queue = [root]
    for u in queue:
        for v in g[u]:
            if root <= v and d[u]+1 < d[v]:
                d[v] = d[u]+1
                queue.append(v)
    return pack(d, 5)


def render():
    out = BEGIN
    for g in (make24(), make78()):
        assert all(len(row) == 3 for row in g)
        out += f'private def rows{len(g)} : Rows where\n'
        for k, col in enumerate('abc'):
            data = pack([sorted(row)[k] for row in g], 7)
            out += f'  {col} := {data}\n'
    data = [levels(g, x) for x in range(78)]
    out += '\nprivate def estimates (root : ℕ) : ℕ :=\n'
    chunks = [pack(data[i:i+26], 390) for i in (0,26,52)]
    out += f'  let codes := if Nat.ble root 25 then {chunks[0]}\n'
    out += f'    else if Nat.ble root 51 then {chunks[1]}\n    else {chunks[2]}\n'
    out += '  Nat.shiftRight codes (Nat.mul 390 (Nat.mod root 26))\n'
    return out + END


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    check = parser.parse_args().check
    original = TARGET.read_text()
    left, tail = original.split(BEGIN)
    _, right = tail.split(END)
    revised = left + render() + right
    if check:
        if original != revised:
            raise SystemExit('Regenerate with python3 tools/witnesses.py')
    else:
        TARGET.write_text(revised)
