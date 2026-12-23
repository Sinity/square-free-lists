# Details

This page supplements the [README](README.md): the structure of the Lean proof, the second derivation, the converse for fixed lists, computations for longer lists, and the numerical checkers.

## The Lean proof

The 291 proof modules occupy about 425 MiB, largely integer witnesses. The charge table is stored as 686 distinct rows and their positions. The proof verifies their properties in the Lean kernel. It does not rely on the C++ or Python checkers, native evaluation, or an imported theorem about this problem.

| Where to start | What to look for |
|---|---|
| [Core](lean/SquareFree/Core.lean) and [Adaptive](lean/SquareFree/Adaptive.lean) | Comparison with ternary continuations and accounting for forbidden squares |
| [Final](lean/SquareFree/Final.lean) | The actual certificate and the proof that it meets the comparison theorem's hypotheses |
| [ActualNumeric](lean/SquareFree/ActualNumeric.lean) and [ActualPairs](lean/SquareFree/ActualPairs.lean) | How the finite inequalities imply the required bounds |
| [QueryBatchAll](lean/SquareFree/QueryBatchAll.lean) | Assembly of 66 batches of exact checks |
| [CheckChain](lean/CheckChain.lean) | The second derivation, Thue's theorem and the converse for fixed lists |
| [Cycles](lean/Cycles.lean) | Nonrepetitive colourings of cycles |

The Lean proof and the computational proof below use different finite representations. For instance Lean covers 2,076,168 rows, including auxiliary histories. The computational checkers can test the numerical argument separately without building Lean.

## The first new letter

[CheckChain.lean](lean/CheckChain.lean) gives a second way to derive the fixed-list result. Suppose we have already written a square-free word using at most three letters. We can keep naming those letters by distinct digits until a fourth letter first appears. The induction reduces the comparison to two questions.

1. **Three letters.** Can we continue `012` in at least as many ways as `010` for each remaining length, using the same three letters?
2. **A fourth letter.** Suppose the prefix uses all three letters. After appending a fresh letter, do arbitrary future three-element lists give at least as many continuations as appending any one old letter and staying with the original alphabet?

The file proves both comparisons and combines them. It uses the verified tables directly and does not import the main theorem. The second comparison is a stronger statement about individual prefixes. The fresh-letter criterion and matching argument were proposed by @BeiningWu on the [Left to Solve problem desk](https://lefttosolve.com/p/square-free-words-from-three-letter-lists) on 19 December 2026.

The two comparisons are `SquareFreeLists.Rooted.h1` and `.h2`, and `.by_reduction` combines them.

## Only constant lists attain the minimum

For example, with three positions the lists `{0,1,2}, {0,1,2}, {0,1,3}` leave 14 square-free words, two more than the 12 words over `{0,1,2}`: after a word ending in `2`, offering `2` again costs nothing, while `3` opens a new branch.

The same file proves a converse for lists that do not depend on earlier choices. If such lists leave exactly as many square-free words of length *n* as one ternary alphabet does, then every list is the same set of three letters.

At a word that can still be completed, a list attaining the minimum has to offer the letter just written, because that choice costs nothing. Words of every length end in each of the three letters, so each list contains all three letters of the first one. The formal argument follows a ternary square-free word through the tree and uses the two comparisons above at every step.

The theorem is `SquareFreeRigidity.unconditional`. It has no unproved hypothesis: the existence of ternary square-free words of every length, which is Thue's theorem, is proved in the same file from the Thue–Morse sequence, as `SquareFreeRigidity.ternaryCount_pos`. `SquareFreeRigidity.rigidity` states the same result with the two comparisons as hypotheses. Lists that may depend on earlier choices can tie with the fixed alphabet in other ways, for example below a word that has no completion.

The standalone [rigidity/Rigidity.lean](rigidity/Rigidity.lean), which imports only Mathlib and states the theorem with `H1` and `H2` as hypotheses, was checked separately against Left to Solve's pinned Lean and Mathlib.

## Colouring cycles

Give the vertices of a cycle lists of at least four colours. Choose a colour *a* for one vertex and delete *a* from the other lists. They keep at least three colours, so the theorem on adaptive lists of three letters colours the remaining path of *n* − 1 vertices without squares in at least *T*(*n* − 1) ways. An arc through the first vertex contains *a* only once, so it is no square. The four choices of *a* give different colourings.

In Lean the vertices are the elements of `ZMod n` in cyclic order. For *n* ≥ 3 this is the usual notion on the cycle graph; the theorems also cover *n* = 1 and 2. Deleting one colour is the step by which [Dujmović, Joret, Kozik and Wood](https://arxiv.org/abs/1112.5524) proved that lists of five colours suffice. The paper's remark on other graphs, such as a cycle with one chord, is a written argument and is not in Lean.

## Lists of four to six letters: computations

The theorem for all lists of at least four letters is now proved in [Square-free words from large lists](https://github.com/Sinity/square-free-large-lists). The computations here came first.

[experiments/qgame.cpp](experiments/qgame.cpp) solves the adaptive game exactly on every square-free word up to renaming, for list sizes 3 to 6 and length up to 13. In that range a fixed alphabet of *q* letters is always optimal, and a letter never used before never leaves fewer words than an old one. Section 13 of the paper describes the ties. [experiments/tree-obstruction.py](experiments/tree-obstruction.py) shows a fixed list sequence of length 18 for which the ternary word tree does not embed in the tree of compatible words. [experiments/unique.py](experiments/unique.py) is a brute-force check of the rigidity theorem for short words. None of this is in Lean.

```sh
python3 experiments/runq.py 8 11 13    # compiles qgame.cpp; seconds
python3 experiments/unique.py          # under a minute
python3 experiments/tree-obstruction.py
```

## Reproduce the computations

Use Python 3.10 or newer and a C++20 compiler with unsigned 128-bit integers. There are no third-party Python packages. From this directory run

```sh
python3 verify.py
python3 independent/verify.py
```

The first command regenerates the two tables in a temporary directory, compares them byte for byte with the supplied files, and checks the inequalities. The second uses separate implementations against the supplied tables. Both commands compile temporary executables. They require assertions. Set `CXX` to the path or name of a different C++ compiler if desired.

| What is being checked | Primary calculation | Independent calculation |
|---|---|---|
| Reference counts and bounds | [Overlap states](transfer/q.cpp) and [rational bounds](transfer/q.py) | [Forbidden-pattern automaton](independent/dfa.cpp) and [interval check](independent/check.py) |
| Error payments | [Suffix tree](prices/fees.py) | [Direct enumeration](independent/prices.py) |
| All lengths, including the infinite tail | [In-place updates](words/bellman.cpp) with [exact scaling](words/bellman.py) | [Synchronous updates and final pair checks](independent/adaptive.cpp) with [separate scaling](independent/adaptive.py) |

The main checker should end with `PASS adaptive all horizons`. The second should end with `Adaptive verification passed`. The reported elapsed times are diagnostic. No proof comparison uses floating point.

The primary calculation verifies the following facts.

* [The reference table](transfer/q.json) contains 10,850 exact short counts for 217 histories and 434 interval endpoints controlling all later horizons.
* [The payment table](prices/first.txt) contains 2,580 pairs of upper bounds. Each line gives the reset length, offset, observed block length, base-four encoding, and two prices in millionths.
* The mixed graph has 1,627,781 states and 24,245,574 actions. Every short horizon passes. At stationary sweep 117, numbering from zero, **no entry decreases** and the minimum reset margin is 4,362,263 in units of 10⁻⁸.

An unchanged sweep proves the entire set of stationary inequalities at the same vector. The proof in the paper explains why this finite test suffices for every remaining length. The independent calculation also checks 130,905,636 admissible pairs at each of the two final transitions.
