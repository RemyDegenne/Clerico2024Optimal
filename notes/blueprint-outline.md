# Blueprint outline

Written 2026-12-13, on LMLExplore `fa6a0a4`.

## Source and scope

- **[Cle24]** E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3, CC BY 4.0, TeX source in `source/`. Separate counters (Theorem 1,
  Propositions 1–6, Corollaries 1–3, Lemmas 1–28, Definitions 1–10).
- **Scope.** Every numbered result of §§2–9: Proposition 1, Lemmas 1–18, Corollaries 1–2,
  Propositions 2–6 and Theorem 1. The appendix results (Lemmas 19–28, Corollary 3) are proof steps.
  Not formalized: the unnumbered applications of §10 (confidence sequences for bounded and
  heavy-tailed means, the ellipse of the heavy-tailed dual class).

## Modelling

- **Sample space.** The paper's closed `X ⊆ ℝⁿ` becomes a type `𝓧` with a Borel σ-algebra, with
  for each result the structure its proof needs: a proper metric space where σ-compactness,
  separability or supports of full mass are used (Lemmas 8, 11, 12, 16–18, Propositions 3, 6,
  Corollary 2, Theorem 1), a metric space elsewhere, a compact or finite one for Propositions 4, 5 and
  Lemma 10, and only a measurable space for §3. This matters: the `unusedArguments` linter rejects
  an unused instance argument, and the statements are frozen.
- **E-variables** are Statlib's `IsEVar` with values in `[0, ∞]`, restricted to those finite
  everywhere (`finiteEVars H`), as in [Cle24, Definition 1]: with `∞` allowed, Corollary 1 fails
  (for `H = {δ₀}` on `{0, 1}`, the e-variable `(1, ∞)` dominates all others).
- **Majorising, optimal, maximal**: `Filter.IsCompleteClass ⊤ (finiteEVars H)` (LMLExplore),
  the paper's "contained in every majorising e-class", and Mathlib's `Maximal`. LMLExplore's
  `Filter.IsMinimalCompleteClass ⊤` is equivalent to optimality (`Filter.isMinimalCompleteClass_iff`
  and `IsCompleteClass.exists_eventuallyEq_of_isAdmissible`).
- **Constraints** `Φ : 𝓧 → V`, `V` a finite-dimensional real inner product space, `H = meanNull Φ {0}`
  (LMLExplore), `Φ` continuous, `H` nonempty; proper / minimal via `intrinsicInterior` / `interior`
  of `convexHull ℝ (range Φ)`. "Finitely / properly constrained" quantify over constraints with
  values in `EuclideanSpace ℝ (Fin m)`.
- **Dual e-class** `{ofReal (1 - ⟪l, Φ⟫) | l ∈ Λ_Φ}`, `Λ_{Φ|S} = dualParams Φ S`.
- **Supports** are Mathlib's `Measure.support`; the restriction `H_S` is a set of measures on the
  subtype `S`. Loosely constrained hypotheses: `looseNull Φ Ψ` with slack constraints indexed by a
  finite type.

## What exists

- **LMLExplore**: `meanNull`, `effectiveDomain`, `meanBets`, `affineEVar`,
  `isAdmissible_affineEVar_singleton` (every bet of an equality constraint is maximal);
  the Larsson–Ramdas–Ruf complete class for finitely many inequality constraints
  (`EValues/ConstraintNull/CompleteClass.lean`, `Admissible.lean`: e-variables are quasi-surely
  below a bet, the quasi-sure filter is the principal filter of a no-arbitrage set,
  `meanNull_singleton_eq_constraintNull`); `Filter.IsCompleteClass`, `IsAdmissible`,
  `IsMinimalCompleteClass` and [LRR26, Lemma 6.2] (`Filter.exists_isMinimalCompleteClass_iff`);
  Ville's inequality and test supermartingales.
- **Clerico2026Sequential** (not yet in LMLExplore): [Cle26b, Proposition 1], the e-variables of
  `meanNull Φ S` are below an affine e-variable (`ForLMLExplore/EValues/MeanNull/CompleteClass.lean`).
- **Mathlib**: `convexHull`, `intrinsicInterior`, Carathéodory (`convexHull_eq_union`), `Measure.support`,
  `iIndepFun`.

## Chapters and areas

| Chapter | Area | Results |
|---|---|---|
| `general.tex` | A | Proposition 1, Lemma 1, Corollary 1, Lemmas 2, 3, Proposition 2 |
| `constraints.tex` | B | Lemmas 4–9, 14, 15 |
| `finite.tex` | C | Lemma 10, Proposition 4 |
| `matching.tex` | D | Lemmas 11–13, Proposition 3 |
| `optimality.tex` | E | Lemmas 16, 17, Corollary 2, Proposition 5, Theorem 1 |
| `extensions.tex` | F | Lemma 18, Proposition 6 |
| `library.tex` | — | Means and convex hulls, one-sided polars, points charged by the null of a mean, functions of mean zero, members that dominate countably many members (R8, R11–R14, R21) |

## Proof routes

- **A.** Lemma 1 from LMLExplore's [LRR26, Lemma 6.2] for the filter `⊤`; Lemma 2 by compactness of
  the e-variables in `[0, ∞)^𝓧`; Lemma 3 by a transfinite (or Zorn) construction with rational
  witnesses; Proposition 2 as in Appendix A; Proposition 1 by Ville's inequality for the wealth.
  As proved: Lemma 3 from LMLExplore's minimal complete class of a dominated null [LRR26,
  Theorem 6.3], the counting measure dominating any hypothesis on a countable space, and Lemma 2 from
  Lemma 3; Proposition 2 from a library-shaped null whose only admissible e-variable is `1`. When
  every point is charged, `exists_isOptimalEClass_iff` (`Cle2024/Lemma1.lean`) passes between the
  optimal e-class and the minimal complete class for the quasi-sure order.
- **B.** (Proved 2026-12-13.) A point `x` is charged by a member of mean `m` exactly when `m` is in an
  open segment from `Φ x` to a point of the convex hull of `Φ(𝓧)`. This gives Lemma 5, and Lemma 4
  in the form used everywhere, `IsConstraint.isProperConstraint_iff`: a constraint is proper exactly
  when `effectiveDomain H = univ` (`Cle2024/Constraint.lean`). A supporting functional for Lemma 6,
  an orthonormal basis of the span for Lemma 7, a member that charges a countable basis and the
  closedness of the charged set for Lemma 8, LMLExplore's `isAdmissible_affineEVar_singleton` for
  Lemma 9, and one-sided polars for Lemmas 14, 15 (`dualParams_eq_oneSidedPolar`, which also gives
  the compactness in Lemma 16 through `isCompact_oneSidedPolar_innerₗ_iff`).
- **C, D, E.** The paper's route: finite spaces through the vertices of the polytope `H`; matching
  sets; compactness of `Λ_Φ` for a minimal constraint; a countable dense set and σ-compactness.
- **C, D, as proved.** The span of a proper constraint is the set of the measurable functions with mean
  `0` under every member, on any sample space (`IsProperConstraint.mem_constraintSpan_iff` in
  `Cle2024/Lemma10.lean`). It comes from a library-shaped fact, R14: under the null of a mean of `Φ`
  equal to `m`, these functions are the linear forms of `Φ - m` on the charged points. Lemma 10 and
  Proposition 3 are then corollaries, without finite matching sets, dimension count or [Cle24,
  Lemma 19]. Proposition 4 is a case of `IsProperConstraint.isOptimalEClass_dualEClass`, without the
  vertices of `H`. Lemmas 11–13 follow the paper.
- **Shortcut for E and F.** For a proper constraint every point is charged (Lemma 4), so the
  quasi-sure filter of the null is `⊤`: LMLExplore's complete class
  (`meanNull_singleton_eq_constraintNull` and `EValues/ConstraintNull/`) or [Cle26b, Proposition 1]
  give the domination by a dual e-variable at every point, and Lemma 9 the maximality. The same
  applies to Proposition 6, whose appendix proof only sketches the Lagrangian step: the loosely
  constrained null is a constraint null with the inequality constraints `±Φ` and `-Ψ i`.

- **E, F, as proved.** `Cle2024/DualEClass.lean` proves the optimality once, for a loosely constrained
  hypothesis on any measurable space: when every combination of `Φ` and the `Ψ i` that is nonnegative
  vanishes (`NoArbitrage`), the bets of [LRR26, Theorem 6.5] for the constraints `±Φ` and `-Ψ i` form a
  minimal complete class. Theorem 1, Proposition 5 and Lemma 17 are the case without slack constraints,
  and Proposition 6 is the general one; none of them uses the topology of `𝓧` beyond the measurability
  of the constraints. Their frozen statements keep `ProperSpace`, `CompactSpace` or the countability of
  `S`, so these theorems carry `@[nolint unusedArguments]` and switch off the syntax linter for unused
  hypotheses, with a comment. Proposition 4 is also a case of
  `IsProperConstraint.isOptimalEClass_dualEClass`. Corollary 2 uses the compactness of the bets
  projected on the span of the values of `Φ`, and Lemma 16 the one-sided polar of `Φ(S)`, with neither
  linear independence on a finite set nor Lemma 13.
  `Cle2024/Restriction.lean` has the restriction of a hypothesis to a set, for Lemma 18, and for
  Lemmas 11 and 12.

## Dependencies

A and B start in parallel. C needs A and B; D needs B and C; E needs B, C and D on the paper's
route, or only B on the shortcut; F needs B, and E or the shortcut.
