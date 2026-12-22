# Square-free words from adaptive lists

[Read the paper, version 3](paper/v3/square-free-lists-v3.pdf) · [LaTeX source](paper/v3/square-free-lists-v3.tex) · [Version 2](paper/v2/square-free-lists-v2.pdf) · [Version 1](square-free-lists.pdf) · [Lean theorems](lean/SquareFree.lean) · [Proof notes](proof.md) · [Ternary estimates](transfer/q.md)

A square is a nonempty block repeated immediately, as in the last four letters of `012020`. At each step you have a choice of three different letters. The list may depend on every letter chosen so far. How few square-free words of length *n* can such a rule leave?

**Giving the same three letters every time attains the minimum, for every length**, and for lists fixed in advance it is the only way to attain it. In particular, even an adversary choosing the next list after observing your choices cannot leave fewer square-free words than the number on a fixed three-letter alphabet.

This is a computer-assisted proof of the counting comparison suggested in [Rosenfeld (2021), p. 10](https://arxiv.org/pdf/2104.09965v2#page=10) and [Rosenfeld (2026), §8](https://arxiv.org/pdf/2611.26768#page=13). Its fixed-list specialization is the [Left to Solve problem](https://lefttosolve.com/p/square-free-words-from-three-letter-lists).

## Verify the theorems in Lean

The [main file](lean/SquareFree.lean) proves the fixed-list conjecture as `OMA.solution` and the adaptive version as `SquareFreeLists.adaptive`. [Check.lean](lean/Check.lean) repeats the [catalogue definitions](https://github.com/lefttosolve2/open-math-agents/blob/a1b7838a4c0d924b38d9067664d5449f1b6970ab/statements/square-free-words-from-three-letter-lists.lean) in a fresh namespace and uses `OMA.solution` as the proof term for the original statement.

From a fresh clone with [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later, run

```sh
cd lean
lake exe cache get
python3 build.py -j 2
```

The toolchain is Lean 4.33.1. The manifest pins Mathlib and its dependencies. The build script asks Lake for small batches in dependency order to limit simultaneous Lean processes. Use `-j 1` for a serial build. Repeating the command reuses finished modules. Budget hours for a full build. The final check prints

```text
'Catalogue.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeLists.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The 287 proof modules occupy about 500 MiB, largely integer witnesses. The proof verifies their properties in the Lean kernel. It does not rely on the C++ or Python checkers, native evaluation, or an imported theorem about this problem.

| Where to start | What to look for |
|---|---|
| [Core](lean/SquareFree/Core.lean) and [Adaptive](lean/SquareFree/Adaptive.lean) | Comparison with ternary continuations and accounting for forbidden squares |
| [Final](lean/SquareFree/Final.lean) | The actual certificate and the proof that it meets the comparison theorem's hypotheses |
| [ActualNumeric](lean/SquareFree/ActualNumeric.lean) and [ActualPairs](lean/SquareFree/ActualPairs.lean) | How the finite inequalities imply the required bounds |
| [QueryBatchAll](lean/SquareFree/QueryBatchAll.lean) | Assembly of 66 batches of exact checks |

The Lean proof and the computational proof below use different finite representations. For instance Lean covers 2,076,168 rows, including auxiliary histories. The computational checkers can test the numerical argument separately without building Lean.

## The first new letter

[CheckChain.lean](lean/CheckChain.lean) gives a second way to derive the fixed-list result. Suppose we have already written a square-free word using at most three letters. We can keep naming those letters by distinct digits until a fourth letter first appears. The induction reduces the comparison to two questions.

1. **Three letters.** Can we continue `012` in at least as many ways as `010` for each remaining length, using the same three letters?
2. **A fourth letter.** Suppose the prefix uses all three letters. After appending a fresh letter, do arbitrary future three-element lists give at least as many continuations as appending any one old letter and staying with the original alphabet?

The file proves both comparisons and combines them. It uses the verified tables directly and does not import the main theorem. The second comparison is a stronger statement about individual prefixes. The fresh-letter criterion and matching argument were proposed by @BeiningWu on the [Left to Solve problem desk](https://lefttosolve.com/p/square-free-words-from-three-letter-lists) on 19 December 2026.

After the build above, check it with

```sh
cd lean
lake env lean CheckChain.lean
```

The file reports the axioms for `SquareFreeLists.Rooted.h1`, `.h2`, `.by_reduction`, `SquareFreeRigidity.unconditional` and `.ternaryCount_pos`.

## Only constant lists attain the minimum

For example, with three positions the lists `{0,1,2}, {0,1,2}, {0,1,3}` leave 14 square-free words, two more than the 12 words over `{0,1,2}`: after a word ending in `2`, offering `2` again costs nothing, while `3` opens a new branch.

The same file proves a converse for lists that do not depend on earlier choices. If such lists leave exactly as many square-free words of length *n* as one ternary alphabet does, then every list is the same set of three letters.

At a word that can still be completed, a list attaining the minimum has to offer the letter just written, because that choice costs nothing. Words of every length end in each of the three letters, so each list contains all three letters of the first one. The formal argument follows a ternary square-free word through the tree and uses the two comparisons above at every step.

The theorem is `SquareFreeRigidity.unconditional`. It has no unproved hypothesis: the existence of ternary square-free words of every length, which is Thue's theorem, is proved in the same file from the Thue–Morse sequence, as `SquareFreeRigidity.ternaryCount_pos`. `SquareFreeRigidity.rigidity` states the same result with the two comparisons as hypotheses. Lists that may depend on earlier choices can tie with the fixed alphabet in other ways, for example below a word that has no completion.

The `CheckChain.lean` check of `SquareFreeRigidity.unconditional` has so far run with `lake env lean` inside an existing local build whose sources are byte-identical to commit `0aeef94`, apart from one unused extra file, with the same manifest and toolchain, not after a clean rebuild. The standalone [rigidity/Rigidity.lean](rigidity/Rigidity.lean), which imports only Mathlib and states the theorem with `H1` and `H2` as hypotheses, was also checked against Left to Solve's pinned Lean and Mathlib.

## Lists of four to six letters (computed, not proved)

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

## Status and provenance

Lean verified both theorems locally, including the finite inequalities. The computations above are independent implementations of the same mathematical argument. No human mathematical review or external certification is claimed.

Sinity directed the research and maintains this project. OpenAI Codex (GPT-6.3 Astra) and Claude Fable 5.2 agents developed and reviewed the argument. Codex agents wrote the formalization, implemented the checkers and prepared the text.

The repository uses the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution of the formal problem. Cited works and dependencies retain their own licences.
