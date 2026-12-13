# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Clerico2024Optimal/`.

**Status.** Phase 1 (2026-12-13): every challenge is generated and compiles; none is proved yet,
and `scripts/comparator-verify.sh` has not been run.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Clerico2024Optimal.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Proposition1 | `proposition_1` |
| Lemma1 | `lemma_1` |
| Corollary1 | `corollary_1` |
| Lemma2 | `lemma_2` |
| Lemma3 | `lemma_3` |
| Proposition2 | `proposition_2` |
| Lemma4 | `lemma_4` |
| Lemma5 | `lemma_5` |
| Lemma6 | `lemma_6` |
| Lemma7 | `lemma_7` |
| Lemma8 | `lemma_8` |
| Proposition3 | `proposition_3` |
| Theorem1 | `theorem_1` |
| Lemma9 | `lemma_9` |
| Lemma10 | `lemma_10` |
| Proposition4 | `proposition_4` |
| Lemma11 | `lemma_11` |
| Lemma12 | `lemma_12` |
| Lemma13 | `lemma_13` |
| Lemma14 | `lemma_14` |
| Lemma15 | `lemma_15` |
| Lemma16 | `lemma_16` |
| Corollary2 | `corollary_2` |
| Lemma17 | `lemma_17` |
| Proposition5 | `proposition_5` |
| Lemma18 | `lemma_18` |
| Proposition6 | `proposition_6` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
