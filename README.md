# Square-free words from adaptive lists

**This repository has moved to [words-from-lists](https://github.com/Sinity/words-from-lists), folder [`papers/three-letters`](https://github.com/Sinity/words-from-lists/tree/main/papers/three-letters), with its history.** New versions of the paper and of the Lean proofs appear only there. This repository stays readable but is no longer maintained.

[Read the paper, version 6](paper/v6/square-free-lists-v6.pdf) · [LaTeX source](paper/v6/square-free-lists-v6.tex) · [Version 5](paper/v5/square-free-lists-v5.pdf) · [Version 4](paper/v4/square-free-lists-v4.pdf) · [Version 3](paper/v3/square-free-lists-v3.pdf) · [Version 2](paper/v2/square-free-lists-v2.pdf) · [Version 1](square-free-lists.pdf) · [Lean theorems](lean/SquareFree.lean) · [Details](DETAILS.md)

A square is a nonempty block repeated immediately, as in the last four letters of `012020`. A word without squares is *square-free*. Suppose that at each step someone offers three different letters, possibly depending on everything written so far, and the next letter must be one of them.

**Offering the same three letters every time leaves the fewest square-free words, for every length.** For lists fixed in advance it is the only way to reach the minimum. Both statements are proved in Lean.

![Two trees of words of length two. With the letters 0, 1, 2 at every step, six words are square-free. If 0, 1, 3 are offered after 2, seven are](paper/figure.svg)

Words of length two. Dashed branches end in a square. Left: always the letters 0, 1, 2. Right: after 2 the letters 0, 1, 3 are offered, which leaves one word more.

For lists of four or more letters see [Square-free words from large lists](https://github.com/Sinity/square-free-large-lists), for cubes and higher powers [Power-free words from lists](https://github.com/Sinity/power-free-lists).

**A consequence for graphs: every cycle can be coloured without repetitions from any lists of four colours.** Without repetitions means that on no arc of 2*k* ≤ *n* vertices do the two halves have the same colours in the same order. On a cycle with *n* vertices at least 4·*T*(*n* − 1) colourings from the lists have this property, where *T*(*m*) is the number of square-free words of length *m* on three letters. The count is new here and also holds when the lists are revealed one vertex at a time. That one such colouring exists also follows at once from Theorem 1.1 of [Rosenfeld (2026)](https://arxiv.org/abs/2611.26768). All of this is proved in Lean.

This is a computer-assisted proof of the counting comparison suggested in [Rosenfeld (2021), p. 10](https://arxiv.org/pdf/2104.09965v2#page=10) and [Rosenfeld (2026), §8](https://arxiv.org/pdf/2611.26768#page=13). Its fixed-list specialization is the [Left to Solve problem](https://lefttosolve.com/p/square-free-words-from-three-letter-lists).

Published at [Hexagon 2612.05606](https://hexagonmath.org/2612.05606) · [Diderot](https://projectdiderot.com/papers/c829a4b7-a285-4ce1-ae7c-1adbc6801381) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000133&version=2). The Palomar entry covers all six theorems in the table.

## Checking it

| Theorem | Lean |
|---|---|
| Lists fixed in advance: the same three letters every time leave the fewest square-free words | `OMA.solution` in [SquareFree.lean](lean/SquareFree.lean) |
| The same for lists that depend on the word so far | `SquareFreeLists.adaptive` in the same file |
| Only constant lists attain the minimum, for lists fixed in advance | `SquareFreeRigidity.unconditional` in [CheckChain.lean](lean/CheckChain.lean) |
| Cycles, lists of at least four colours: at least 4·*T*(*n* − 1) nonrepetitive colourings | `SquareFreeCycles.count` in [Cycles.lean](lean/Cycles.lean) |
| The same with lists revealed one vertex at a time | `SquareFreeCycles.adaptive_count` |
| Every cycle has such a colouring | `SquareFreeCycles.exists_colouring` |

[Challenge.lean](lean/Challenge.lean) states these six theorems using Mathlib only. The [main file](lean/SquareFree.lean) proves the fixed-list conjecture as `OMA.solution` and the adaptive version as `SquareFreeLists.adaptive`. [Check.lean](lean/Check.lean) repeats the [catalogue definitions](https://github.com/lefttosolve2/open-math-agents/blob/a1b7838a4c0d924b38d9067664d5449f1b6970ab/statements/square-free-words-from-three-letter-lists.lean) in a fresh namespace and uses `OMA.solution` as the proof term for the original statement.

From a fresh clone with [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later, run

```sh
cd lean
lake exe cache get
python3 build.py -j 2
```

The toolchain is Lean 4.37.1. (Up to version 3 of the paper it was 4.33.1; see the history of this folder.) The manifest pins Mathlib and its dependencies. The build script asks Lake for small batches in dependency order to limit simultaneous Lean processes. Use `-j 1` for a serial build. Repeating the command reuses finished modules. Budget hours for a full build. The final check prints

```text
'Catalogue.main' depends on axioms: [propext, Classical.choice, Quot.sound]
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeLists.adaptive' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeRigidity.unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeCycles.adaptive_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeCycles.count' depends on axioms: [propext, Classical.choice, Quot.sound]
'SquareFreeCycles.exists_colouring' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof uses 291 modules, about 425 MiB, mostly integer witnesses whose properties the Lean kernel verifies. It does not rely on the C++ or Python checkers, native evaluation, or an imported theorem about this problem.

For version 4 every module of the project was compiled from nothing in a fresh clone, with only Mathlib precompiled. This took a little more than three hours on one desktop machine, with at most 5.5 GB of memory, and the final check printed the lines above.

Three further checks accepted all six theorems, with no axioms but the three above. Comparator compared the statements with [Challenge.lean](lean/Challenge.lean) and checked the proofs with Lean's own kernel. The independent checkers NanoDa and con-ron checked the exported proofs. All of this ran on our own machine.

The standalone [rigidity/Rigidity.lean](rigidity/Rigidity.lean), which imports only Mathlib and states the theorem with the two comparisons described in [DETAILS.md](DETAILS.md#the-first-new-letter) as hypotheses, was checked separately against Left to Solve's pinned Lean and Mathlib.

## Checking the computations without Lean

Two separate sets of programs check the same mathematical argument in exact arithmetic. They need Python 3.10 or newer and a C++20 compiler with unsigned 128-bit integers.

```sh
python3 verify.py               # ends with: PASS adaptive all horizons
python3 independent/verify.py   # ends with: Adaptive verification passed
```

[DETAILS.md](DETAILS.md) says what each program checks, where to start reading the Lean proof, how the first new letter gives a second derivation, and what exact computations show for lists of four to six letters. The [proof notes](proof.md) and the [ternary estimates](transfer/q.md) give the mathematics.

## Related projects

- [Square-free words from large lists](https://github.com/Sinity/square-free-large-lists): lists of four or more letters.
- [Power-free words from lists](https://github.com/Sinity/power-free-lists): cubes, overlaps and all exponents above 2, for lists of three or more letters.

## Sources and contributions

Lean verified all six theorems, including the finite inequalities. The computations above are independent implementations of the same mathematical argument. No human mathematical review or external certification is claimed.

Sinity directed the research and maintains this project. OpenAI Codex (GPT-6.3 Astra) and Claude Fable 5.2 agents developed and reviewed the argument. Codex agents wrote the formalization, implemented the checkers and prepared the text. Claude agents proved the uniqueness theorem for fixed lists, Thue's theorem and the theorems on cycles in Lean, and ported the proof to Lean 4.37.1.

The comparison at the first new letter and the matching induction, used in the second derivation in [CheckChain.lean](lean/CheckChain.lean) and in the proof that only constant lists attain the minimum, were proposed by BeiningWu on the [Left to Solve desk](https://lefttosolve.com/api/desk/board?problem=square-free-words-from-three-letter-lists&since=0) (note 2902493, 19 December 2026).

The whole repository, including the paper, is licensed under [Apache-2.0](LICENSE). The paper is also available under CC BY 4.0. See [NOTICE](NOTICE) for this and for attribution of the formal problem. Cited works and dependencies retain their own licences.
