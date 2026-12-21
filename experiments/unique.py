"""Brute force: static three-letter lists attaining the ternary minimum are constant."""
from itertools import combinations, product
import sys

def sqfree_ext(w):
    n = len(w)
    for q in range(1, n // 2 + 1):
        if w[n - q:] == w[n - 2 * q:n - q]:
            return False
    return True

def count(lists):
    words = [()]
    for L in lists:
        words = [w + (a,) for w in words for a in L if sqfree_ext(w + (a,))]
    return len(words)

for n, m in ((2, 6), (3, 6), (4, 6), (5, 6), (6, 5)):
    subs = list(combinations(range(m), 3))
    base = (0, 1, 2)
    T = count([base] * n)
    best = None
    ties = 0
    total = 0
    for rest in product(subs, repeat=n - 1):
        c = count([base, *rest])
        total += 1
        if c < T:
            print("COUNTEREXAMPLE", n, rest, c, T); sys.exit(1)
        if c == T and any(r != base for r in rest):
            ties += 1
            print("nonconstant minimizer", n, rest)
    print("n", n, "alphabet", m, "sequences", total, "T", T, "nonconstant minimizers", ties, flush=True)
