/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.DualEClass
import LMLExplore.EValues.MeanNull.Admissible

/-!
# Corollary 2: sequential compactness of the dual e-class

For a proper constraint, every sequence in the dual e-class has a subsequence that converges at
every point to a member of the dual e-class [Cle24, Corollary 2].

The paper passes to a minimal constraint, whose parameters form a compact set. Here the parameters
of any proper constraint are projected on the span of the values of `Φ`, which does not change the
e-variables; the projections lie in a compact set, by the compactness of the bets of the null of a
mean in LMLExplore.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [MetricSpace 𝓧] [ProperSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

-- The statement keeps the hypotheses of [Cle24], which the proof does not all use.
set_option linter.unusedSectionVars false in
/-- **The dual e-class is sequentially compact for pointwise convergence** [Cle24, Corollary 2]. The
proof does not use that `𝓧` is proper. -/
@[nolint unusedArguments]
theorem corollary_2 (hΦ : IsProperConstraint H Φ) {E : ℕ → 𝓧 → ℝ≥0∞}
    (hE : ∀ i, E i ∈ dualEClass Φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ E' ∈ dualEClass Φ, ∀ x, Tendsto (fun i ↦ E (φ i) x) atTop (𝓝 (E' x)) := by
  borelize V
  have hΦm : Measurable Φ := hΦ.1.1.measurable
  choose l hl hEl using hE
  -- the parameters, up to sign, projected on the direction of the span of the values of `Φ`, lie in
  -- a compact set, and the projection does not change the e-variables
  let W := (meanSpan Φ {0}).direction
  have hbet i : -l i ∈ meanBets Φ {0} := (hΦ.mem_meanBets_iff _).2 (by rw [neg_neg]; exact hl i)
  have hproj i : E i = fun x ↦ ENNReal.ofReal (1 + ⟪W.starProjection (-l i), Φ x⟫) := by
    rw [← hΦ.affineEVar_eq, affineEVar_starProjection, hΦ.affineEVar_eq, hEl i]
    simp [sub_eq_add_neg]
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_meanBets_inter_direction hΦm (S := {0})).tendsto_subseq
    fun i ↦ ⟨starProjection_mem_meanBets_iff.2 (hbet i), W.starProjection_apply_mem (-l i)⟩
  refine ⟨φ, hφ, fun x ↦ ENNReal.ofReal (1 - ⟪-a, Φ x⟫),
    ⟨-a, (hΦ.mem_meanBets_iff a).1 ha.1, rfl⟩, fun x ↦ ?_⟩
  simp only [hproj, inner_neg_left, sub_neg_eq_add]
  exact ENNReal.tendsto_ofReal ((hlim.inner tendsto_const_nhds).const_add 1)

end Clerico2024Optimal
