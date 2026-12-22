#!/usr/bin/env python3
"""Independent finite tests for the two ladder orders and the restriction maps.

Run with ordinary python3.  No imports beyond the standard library. Coordinates
are given in units of one half in all marker fields.
"""
from functools import lru_cache
from itertools import combinations, product


def require(good, label):
    if not good:
        raise AssertionError(label)


def positions(x, s, n, upper, mark, threshold, ident, refine=True):
    """Sort keys in increasing order for the actual lists."""
    window = (tuple(reversed(x[1:])), tuple(reversed(x[:-1])))
    result = []
    step = s if upper else s + 1
    for i in reversed(range(n)):
        t, a = divmod(i, step)
        key = -a * (n + 1) + (t if upper else -t)
        w, field = (), 0
        if refine and i in (0, step):
            key = 0
            j = int(i != 0)
            w, field = window[j], threshold if j else mark
        result.append((x[-1-t], key, w, field, ident))
    require(all(i < j for i, j in zip(result, result[1:])), "list order")
    return result


def joint_word(A, B):
    """Literal left-to-right type, independent of the inequality tests."""
    data = [(x, '0') for x in A] + [(x, '1') for x in B]
    data.sort()
    require(all(x[0] != y[0] for x, y in zip(data, data[1:])), 'collision')
    return ''.join(z for _, z in data)


def target(n, s):
    return '0'*s + '01'*(n-s) + '1'*s


def check_words():
    num = 0
    for s in range(1, 8):
        n = 2*s*s + 1
        d = 2*s + 1
        tuples = list(combinations(range(d+2), d))
        # Test shifted and unshifted windows. Duplicate labels with different
        # copy identifiers are allowed. Use distinct non-tied marker fields.
        for upper in (False, True):
            z = {(x, a): positions(x, s, n, upper, a, 3, 0)
                 for x in tuples for a in (2, 4)}
            v = {x: positions(x, s, n, upper, 2, 3, 1) for x in tuples}
            for (u, a), A in z.items():
                for x, B in v.items():
                    good = joint_word(A, B) == target(n, s)
                    left = (u[:0:-1], a)
                    right = (x[-2::-1], 3)
                    needed = (left < right) if upper else (right < left)
                    require(not good or needed, 'necessary comparison')
                    if u[1:] == x[:-1]:
                        require(good == needed, 'comparison on arrow')
                    num += 1
    return num


def check_hereditary():
    for s in range(1, 65):
        for n in (2*s*s + 1, 4*(s+1)**2 + 1):
            d = 1 + (n-1)//(s+1)
            u, x = tuple(range(d)), tuple(range(1, d+1))
            A = positions(u, s, n, False, 0, 0, 0, False)
            B = positions(x, s, n, False, 0, 0, 1, False)
            require(joint_word(A, B) == target(n, s), 'ordinary lower order')
            require(all(A[i] < B[i-s] and B[i] < A[i+s+1]
                        for i in range(s+1, n-s-1)), 'coordinate inequalities')
    return 128


def forest_test(fault=None):
    """Build a finite tree with multiple vertices per node and required
    witnesses of distinct tags at several depths. Check every possible
    predecessor, including sibling copies with identical shift labels."""
    q = 3
    d = 2*4+1
    records = []
    for k in range(4):
        for path in product(range(2), repeat=k):
            for a in range(q):
                records.append((path, a, tuple(range(k, k+d))))
    P = len(records)
    f = {}
    requirements = {}
    for i, (path, _, _) in enumerate(records):
        f[i] = {z: 0 for z in range(i)}
        requirements[i] = {}
        for z, (other, h, _) in enumerate(records[:i]):
            if path[:len(other)] == other or fault == "siblings":
                if path == other and fault == "same node":
                    continue
                f[i][z] = 2*h + 1
                if len(path) == len(other) + 1 and path[:-1] == other:
                    # Some, but not all, tags are requested.
                    if (i+h) % 4:
                        requirements[i][h] = z

    @lru_cache(maxsize=None)
    def entries(i, j):
        _, k, x = records[i]
        h, upper = divmod(j, 2)
        s = 1 + (j*5+2) % 4
        n = 2*s*s+1
        M = 0 if k < h else 2*(i+1) if k == h else (-4 if upper else 2*(P+2))
        if fault == "lower saturation" and k > h and not upper:
            M = 0
        if fault == "upper saturation" and k > h and upper:
            M = 2*(P+2)
        w = requirements[i].get(h)
        if w is None:
            T = 2*(P+1) if upper else 0
        else:
            T = 2*(w+1) + (1 if upper else -1)
            if fault == "wrong target":
                T += 2
        if fault == "rank":
            M = 2*(P+1)-M if k == h else M
        return positions(x, s, n, upper, M, T, i), target(n, s)

    tests = 0
    for i, goals in requirements.items():
        p = records[i][0]
        for z, value in f[i].items():
            if value:
                require(p[:len(records[z][0])] == records[z][0], 'inactive sibling')
                require(all(f[i][j] == f[z][j] for j in range(z)), 'restriction')
        for h, w in goals.items():
            value = 2*h+1
            predecessors = []
            for z in range(i):
                if f[i][z] != value:
                    continue
                if all(joint_word(entries(z,j)[0], entries(i,j)[0]) == entries(i,j)[1]
                       for j in range(value+1)):
                    predecessors.append(z)
            require(predecessors == [w], 'unique requested predecessor')
            tests += 1
    return tests


if __name__ == '__main__':
    print("Pairs of words:", check_words())
    print("Hereditary block tests:", check_hereditary())
    print("Forest edges with unique predecessor:", forest_test())
    for fault in ("wrong target", "lower saturation", "upper saturation",
                  "same node", "siblings", "rank"):
        try:
            forest_test(fault)
        except AssertionError as error:
            print("Rejected", fault, "-", error)
        else:
            raise AssertionError("Undetected fault: "+fault)
