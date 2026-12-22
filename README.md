# Square-free words from adaptive lists

[Read the paper, version 3](paper/v3/square-free-lists-v3.pdf) · [LaTeX source](paper/v3/square-free-lists-v3.tex) · [Version 2](paper/v2/square-free-lists-v2.pdf) · [Version 1](square-free-lists.pdf) · [Lean theorems](lean/SquareFree.lean) · [Details](DETAILS.md)

[Hexagon 2612.05606](https://hexagonmath.org/2612.05606) · [Diderot](https://projectdiderot.com/papers/ab77e272-def8-4c0d-8249-aa1a1204d6ad) · [Palomar registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000133&version=1). The PDF in this repository has a newer layout. Its content is the same as that of the version on Hexagon and Diderot.

A square is a nonempty block repeated immediately, as in the last four letters of `012020`. A word without squares is *square-free*. Suppose that at each step someone offers three different letters, possibly depending on everything written so far, and the next letter must be one of them.

**Offering the same three letters every time leaves the fewest square-free words, for every length.** For lists fixed in advance it is the only way to reach the minimum. Both statements are proved in Lean.

![Two trees of words of length two. With the letters 0, 1, 2 at every step, six words are square-free. If 0, 1, 3 are offered after 2, seven are](paper/figure.svg)

Words of length two. Dashed branches end in a square. Left: always the letters 0, 1, 2. Right: after 2 the letters 0, 1, 3 are offered, which leaves one word more.

This is a computer-assisted proof of the counting comparison suggested in [Rosenfeld (2021), p. 10](https://arxiv.org/pdf/2104.09965v2#page=10) and [Rosenfeld (2026), §8](https://arxiv.org/pdf/2611.26768#page=13). Its fixed-list specialization is the [Left to Solve problem](https://lefttosolve.com/p/square-free-words-from-three-letter-lists).

## Checking it in Lean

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

The proof uses 287 modules, about 500 MiB, mostly integer witnesses whose properties the Lean kernel verifies. It does not rely on the C++ or Python checkers, native evaluation, or an imported theorem about this problem.

The converse for lists fixed in advance is `SquareFreeRigidity.unconditional` in [CheckChain.lean](lean/CheckChain.lean). After the build, check it with

```sh
lake env lean CheckChain.lean
```

The `CheckChain.lean` check of `SquareFreeRigidity.unconditional` has so far run with `lake env lean` inside an existing local build whose sources are byte-identical to commit `0aeef94`, apart from one unused extra file, with the same manifest and toolchain, not after a clean rebuild. The standalone [rigidity/Rigidity.lean](rigidity/Rigidity.lean), which imports only Mathlib and states the theorem with the two comparisons described in [DETAILS.md](DETAILS.md#the-first-new-letter) as hypotheses, was also checked against Left to Solve's pinned Lean and Mathlib.

## Checking the computations without Lean

Two separate sets of programs check the same mathematical argument in exact arithmetic. They need Python 3.10 or newer and a C++20 compiler with unsigned 128-bit integers.

```sh
python3 verify.py               # ends with: PASS adaptive all horizons
python3 independent/verify.py   # ends with: Adaptive verification passed
```

[DETAILS.md](DETAILS.md) says what each program checks, where to start reading the Lean proof, how the first new letter gives a second derivation, and what exact computations suggest for lists of four to six letters. The [proof notes](proof.md) and the [ternary estimates](transfer/q.md) give the mathematics.

## Status and provenance

Lean verified both theorems locally, including the finite inequalities. The computations above are independent implementations of the same mathematical argument. No human mathematical review or external certification is claimed.

Sinity directed the research and maintains this project. OpenAI Codex (GPT-6.3 Astra) and Claude Fable 5.2 agents developed and reviewed the argument. Codex agents wrote the formalization, implemented the checkers and prepared the text. Claude agents proved the uniqueness theorem for fixed lists and Thue's theorem in Lean.

The repository uses the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution of the formal problem. Cited works and dependencies retain their own licences.
