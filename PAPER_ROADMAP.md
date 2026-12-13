# Paper roadmap: Optimal e-value testing for properly constrained hypotheses

Paper: RemyDegenne/Clerico2024Optimal · LMLExplore fa6a0a4b7bfe · LMLRoadmaps a61e88a0740c · Refreshed 2026-12-13

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | Admissible elements, complete classes and the minimal complete class lemma, for the pointwise order | exists | `Filter.exists_isMinimalCompleteClass_iff` | – | |
| R2 | Minimal complete class of the e-variables of a dominated null | exists | `ProbabilityTheory.exists_isMinimalCompleteClass_isEVar_of_absolutelyContinuous` | – | |
| R3 | Products of e-variables chosen from the past are test supermartingales, and Ville's inequality | exists | `ProbabilityTheory.isTestSupermartingale_prod_sequentialNull` | – | |
| R4 | Null of a mean, the points it charges, and its affine e-variables | exists | `ProbabilityTheory.quasiSure_meanNull_eq_principal_effectiveDomain` | – | |
| R5 | For an equality constraint, the affine e-variable of every bet is maximal at every point | exists | `ProbabilityTheory.isAdmissible_affineEVar_singleton` | – | |
| R6 | Complete class theorem for finitely many constraints, at every point of a set without arbitrage | exists | `ProbabilityTheory.IsEVar.exists_mem_constraintBets_le_of_noArbitrageOn` | – | |
| R7 | The bets form a minimal complete class under a constraint qualification | exists | `ProbabilityTheory.isMinimalCompleteClass_ofReal_one_add` | – | |
| R8 | The means of a statistic are the points of the convex hull of its range | exists | `MeasureTheory.mem_convexHull_range_iff` | – | |
| R9 | Relative interior of a convex set and proper separation in finite dimension | exists | `Convex.notMem_intrinsicInterior_iff` | – | |
| R10 | Support of a measure: full mass, finite sums, images | exists | `MeasureTheory.Measure.support_map_eq_closure_image` | – | |
| R11 | One-sided polar of a set, compact exactly when the origin is interior to the convex hull | staged | S1 | proved | `ForLMLExplore/Analysis/Convex/Polar.lean` |
| R12 | The null of a mean charges every point exactly when the mean set meets the relative interior of the convex hull of the values | staged | S2 | proved | `ForLMLExplore/EValues/MeanNull/EffectiveDomain.lean` |
| R13 | Countably many sets charged by a constraint null are charged by a single member | staged | S3 | proved | `ForLMLExplore/EValues/ConstraintNull/CountableMixture.lean` |
| R14 | The functions of mean zero under every member of an equality-constraint null are the combinations of the constraints | staged | S4 | proved | `ForLMLExplore/EValues/MeanNull/MeanZero.lean` |
| R15 | A null that charges every point and has no minimal complete class of e-variables | staged | S5 | proved | `ForLMLExplore/EValues/Examples/NoMinimalCompleteClass.lean` |
| R16 | Majorising and optimal e-classes of finite e-variables, the testing game, finite and countable spaces (§§2–3) | paper | | proved | `Cle2024/Defs.lean`, `Cle2024/Proposition1.lean`, `Cle2024/Lemma1.lean`, `Cle2024/Corollary1.lean`, `Cle2024/Lemma2.lean`, `Cle2024/Lemma3.lean`, `Cle2024/Proposition2.lean` |
| R17 | Proper and minimal constraints, and the dual e-class (§§4–5) | paper | | proved | `Cle2024/Constraint.lean`, `Cle2024/Lemma4.lean`, `Cle2024/Lemma5.lean`, `Cle2024/Lemma6.lean`, `Cle2024/Lemma7.lean`, `Cle2024/Lemma8.lean`, `Cle2024/Lemma9.lean`, `Cle2024/Lemma14.lean`, `Cle2024/Lemma15.lean` |
| R18 | Finite spaces, compatible and matching sets, and the span of a constraint (§§6–7) | paper | | proved | `Cle2024/Lemma10.lean`, `Cle2024/Proposition4.lean`, `Cle2024/Lemma11.lean`, `Cle2024/Lemma12.lean`, `Cle2024/Lemma13.lean`, `Cle2024/Proposition3.lean` |
| R19 | Compact parameter sets and optimality of the dual e-class (§8) | paper | | proved | `Cle2024/DualEClass.lean`, `Cle2024/Lemma16.lean`, `Cle2024/Corollary2.lean`, `Cle2024/Lemma17.lean`, `Cle2024/Proposition5.lean`, `Cle2024/Theorem1.lean` |
| R20 | Union of the supports, and loosely constrained hypotheses (§9) | paper | | proved | `Cle2024/Restriction.lean`, `Cle2024/Lemma18.lean`, `Cle2024/Proposition6.lean` |
| R21 | A compact set interior to a convex hull is interior to the convex hull of finitely many of the points (Steinitz) | staged | S6 | proved | `ForLMLExplore/Analysis/Convex/InteriorConvexHull.lean` |

## Notes

- R2: gives Lemmas 2 and 3 with neither the compactness argument nor the transfinite construction of
  the paper. On a countable space whose points are all charged, the quasi-sure filter of the null is
  `⊤` and the null is dominated by the counting measure; this step was checked in Lean. When every
  point is charged, e-variables are finite everywhere, so `finiteEVars H` is `{E | IsEVar E H}`.
- R3: `mem_sequentialNull_of_indep` puts the law of independent draws in the sequential null, and
  `IsTestSupermartingale.measure_exists_le_le` is Ville's inequality. This is Proposition 1.
- R4: for `S = {0}`, `preimage_meanSpan` describes the charged points as the preimage of an affine
  subspace, closed when `Φ` is continuous. They are the union of the supports of Lemma 18.
- R5, R6: with every point charged (R12), they give Lemma 9 and Theorem 1 at every point, through
  `meanNull_singleton_eq_constraintNull` and `noArbitrageOn_effectiveDomain_constraintNull`. Lemma 17
  and Propositions 4 and 5 are then special cases, with no σ-compactness argument. LMLExplore pull
  request #920, open at the date above (`Item: R11` of RemyDegenne/Clerico2026Sequential), states R6
  for a mean in a convex set with the affine e-variables (`isCompleteClass_affineEVar`); once it is
  in the pin, use it.
- R7: for Proposition 6, the null is the constraint null of `±Φ` in coordinates and of the `-Ψ i`. The
  qualification holds: a combination of `Φ` and the `Ψ i` that is nonnegative at every point vanishes
  when the origin is in the relative interior of the convex hull of the values of `(Φ, Ψ)`.
- R8: the blueprint's `lem:mean-hull`. The forward direction for a law carried by a set is
  `Convex.integral_mem_of_finiteDimensional`; the finitely supported laws come from Mathlib's
  `mem_convexHull_iff_exists_fintype` and `isProbabilityMeasure_sum_smul_dirac`. A law whose mean lies
  in a face is carried by the face (`Convex.ae_mem_of_integral_mem_of_isExtreme`).
- R10: in Tau Ceti and Mathlib (`Measure.support_mem_ae`, `Measure.support_add`).
- R11: Mathlib's `LinearMap.polar` and Tau Ceti's bipolar theorem are for the absolute polar,
  `‖l y‖ ≤ 1`. `dualParams Φ S` is the one-sided polar of `Φ '' S`, so this gives Lemmas 14 and 15
  and the compactness in Lemma 16. The equivalence needs a nonempty set: in dimension `0` the polar
  of `∅` is compact. `LinearMap.oneSidedPolar B s` is defined for a pairing `B`, as Mathlib's
  `LinearMap.polar`; the theorems are for the pairing of a space with its dual and for the inner
  product. The file also has the supporting functional of a convex set with empty interior
  (`Convex.exists_ne_zero_forall_le_of_notMem_interior`), which Lemma 6 uses.
- R12: LMLExplore pull request #920 has the mean in the relative interior, under the same name
  (`exists_mem_meanNull_integral_mem_intrinsicInterior`), and the finitely supported members, as
  `exists_sum_smul_dirac_mem_meanNull_of_mem_effectiveDomain`: once it is merged, port only the rest.
  Here the finitely supported members and the description by the smallest face come from a pointwise
  one (`mem_effectiveDomain_meanNull_iff`), for any set `S`. The mean in the relative interior and the
  equivalence need `S` convex, and the equivalence a nonempty space.
- R13: LMLExplore has the case of finitely many sets and any convex null
  (`Convex.exists_mem_forall_measure_ne_zero`). A constraint null is not σ-convex, so the weights of
  the mixture must be small enough to integrate the constraints. Lemma 8 uses it with a
  countable basis. No measurability of the sets or of the constraints is needed.
- R14: from `forall_integral_nonpos_iff_exists_ae_le` for `f` and `-f`, and the absence of arbitrage
  on the effective domain. Lemma 10 and Proposition 3 are corollaries, with no finite matching sets
  (`IsProperConstraint.mem_constraintSpan_iff`). The file also characterises when the null of a mean is
  contained in another one, by a linear map between the two centred statistics. The null of finitely many
  constraints and the null of a mean are in the same file: a port can put the first theorem in
  `EValues/ConstraintNull/`.
- R15: the null of Proposition 2, the laws with mass at least `1 / 2` at `0` and the uniform law, has
  the same e-variables as the null of S5. EValues 1.4 cites the null of S5 for another purpose, that
  some hypotheses of its finitary complete classes cannot be dropped, so the item is not a target.
  Proved for any probability measure that charges no point in place of the uniform law, and for the
  larger nulls with the same e-variables, which include that of Proposition 2. Its blueprint
  environments are in `examples.tex`, not `library.tex`.
- R19, R20: `NoArbitrage.isOptimalEClass_looseDualEClass` is the common source of Theorem 1 and of
  Proposition 6, from R7, on any measurable space. Corollary 2 comes from the compactness of the bets in
  LMLExplore (`isCompact_meanBets_inter_direction`).
- R21: the qualitative form, with no bound on the number of points. Lemma 16 uses it for a point. The
  proof is short, from Mathlib's `Convex.exists_subset_interior_convexHull_finset_of_isCompact`.

## Proposed targets

### S1. One-sided polars

Suggested home: `Analysis/Convex/`. For a set `A` in a real topological vector space `E`, define the
one-sided polar `A° = {l ∈ E* | ∀ y ∈ A, l y ≤ 1}`, next to Mathlib's absolute polar, and for a real
inner product space its form `{l | ∀ y ∈ A, ⟪l, y⟫ ≤ 1}`.

- Basic theory: `A°` is convex, weak-* closed and contains `0`; it is antitone in `A`; the polar of a
  union is the intersection of the polars; `A`, its convex hull, its closure and `A ∪ {0}` have the same polar;
  for a cone it is the polar cone, and for a balanced set it is the absolute polar.
- The one-sided bipolar theorem: in a locally convex space, the bipolar of `A` is the closed convex
  hull of `A ∪ {0}` [Roc70, Theorem 14.5].
- Boundedness: in a normed space, the polar is bounded when `0` is interior to the closed convex hull
  of `A`. In finite dimension, for `A` nonempty, it is compact exactly when `0` is interior to the
  convex hull of `A` [Roc70, Corollary 14.5.1], with no closedness of `A`.

References: [Roc70] R. T. Rockafellar, *Convex Analysis*, 1970, §14. Used by [Cle24, Lemmas 14–16].

### S2. The points charged by the null of a mean

Suggested home: `EValues/MeanNull/`, after EValues 1.4. Let `Φ : 𝓧 → V` be measurable on any measurable
space, with values in a finite-dimensional real normed space, and `S ⊆ V` convex, not necessarily
closed.

- The effective domain of `meanNull Φ S` is the preimage under `Φ` of the smallest face of the convex
  hull of the range of `Φ` that contains the points of `S` in this hull.
- For `𝓧` nonempty, the null charges every point exactly when `S` meets the relative interior of the
  convex hull of the range of `Φ`. This is the condition under which the pointwise complete class of
  EValues 1.4 holds at every point, and the case `S = {0}` is the properly constrained hypotheses of
  [Cle24, Definition 5].
- Each charged point is charged by a finitely supported member of the null.

References: [Cle24, Lemmas 4, 5]; [Cle26b] E. Clerico, *Sequential testing of conditionally constrained
hypotheses*, arXiv:2606.06769v2, §3.

### S3. Members of a constraint null that charge countably many sets

Suggested home: `EValues/ConstraintNull/`. For a countable set of measurable constraints on any
measurable space, if each set of a countable family is charged by some member of the constraint null,
then a single member charges all of them. The same holds for the null of a mean of a
finite-dimensional statistic in any convex set, closed or not.

- The member is a countable mixture whose weights are small enough for every constraint to stay
  integrable. Without this choice the mixture may not integrate the constraints.
- Corollary: on a second-countable space, the null has a member of full support as soon as the points
  that it charges are dense.
- Corollary: when the null is dominated by an s-finite measure, one of its members has the polar sets
  of the null as its null sets, so the quasi-sure filter of the null is the almost sure filter of one
  member.

References: [Cle24, Lemma 8]; for general dominated nulls, the Halmos–Savage lemma in EValues 0.5.

### S4. The functions of mean zero under a constraint null

Suggested home: `EValues/ConstraintNull/` and `EValues/MeanNull/`. For finitely many measurable
constraints `g i` on any measurable space and a measurable `f`:

- `f` has integral `0` under every member of the null exactly when both `f` and `-f` are quasi-surely
  equal to a nonnegative combination of the constraints;
- for the null of a mean of `Φ` equal to `m`, with `Φ` valued in a finite-dimensional inner product
  space, this says `f x = ⟪l, Φ x - m⟫` at every point that the null charges, for some `l`;
- for two statistics `Φ` and `Φ'`, with values in two spaces, the null of a mean of `Φ` equal to `m` is
  contained in the null of a mean of `Φ'` equal to `m'` exactly when `Φ' - m'` is a linear function of
  `Φ - m` on the points that the first null charges;
- so two statistics that define the same null by equality constraints have the same functions
  `⟪l, Φ - m⟫` and `⟪l', Φ' - m'⟫` on the points that the null charges: the span of the constraints is
  determined by the null.

References: [Cle24, Lemma 10, Proposition 3]; a corollary of [LRR26, Theorem 3.1] (M. Larsson, A. Ramdas
and J. Ruf, *Testing hypotheses generated by constraints*, arXiv:2504.02974v5).

### S5. A null with no minimal complete class

Suggested home: `EValues/Examples/`. On `[0, 1]`, for the null made of the uniform law and the laws
`(δ 0 + δ x) / 2`, `x ∈ [0, 1]`, prove that the constant `1` is the only admissible e-variable, hence that
an e-variable with a value above `1` is dominated by no admissible one and that the e-variables have no
minimal complete class. So the reference measure cannot be dropped from [LRR26, Theorem 6.3], although
this null charges every point.

References: [LRR26, Example 6.4]; [Cle24, Proposition 2], for a larger null with the same e-variables.

### S6. Steinitz's theorem on interior points of convex hulls

Suggested home: `Analysis/Convex/`, next to Carathéodory's theorem. Let `E` be a real normed space of
finite dimension `d` and `s ⊆ E`.

- A compact set contained in the interior of the convex hull of `s` is contained in the interior of the
  convex hull of finitely many points of `s`.
- Steinitz's theorem: a point interior to the convex hull of `s` is interior to the convex hull of at
  most `2 * d` points of `s`, and the bound is attained by the `± e_i` of a basis.
- The relative form: a point of the relative interior of the convex hull of `s` is in the relative
  interior of the convex hull of finitely many points of `s` with the same affine span.

References: E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. reine angew. Math. 143
(1913). Used by [Cle24, Lemma 16].
