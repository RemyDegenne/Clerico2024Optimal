/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.ForLMLExplore.EValues.MeanNull.MeanZero

/-!
# Lemma 10: the span on a finite sample space

On a finite sample space, the span of a constraint of a properly constrained hypothesis is the set
of the functions with mean `0` under every member, the orthogonal of the hypothesis
[Cle24, Lemma 10]. On any sample space, the span is the set of the measurable functions with this
property (`IsProperConstraint.mem_constraintSpan_iff`).

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

/-- The span of a proper constraint is the set of the measurable functions with mean `0` under every
member of the hypothesis. -/
lemma IsProperConstraint.mem_constraintSpan_iff {𝓧 V : Type*} [TopologicalSpace 𝓧]
    [MeasurableSpace 𝓧] [OpensMeasurableSpace 𝓧] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)} {Φ : 𝓧 → V} (hΦ : IsProperConstraint H Φ)
    {f : 𝓧 → ℝ} : f ∈ constraintSpan Φ ↔ Measurable f ∧ ∀ P ∈ H, ∫ x, f x ∂P = 0 := by
  borelize V
  have hm := hΦ.1.1.measurable
  have hD := hΦ.1.isProperConstraint_iff.1 hΦ
  have hspan : f ∈ constraintSpan Φ ↔ ∃ l : V, ∀ x, f x = ⟪l, Φ x⟫ := by
    simp [constraintSpan, funext_iff, eq_comm]
  have hmeas (h : ∃ l : V, ∀ x, f x = ⟪l, Φ x⟫) : Measurable f := by
    obtain ⟨l, hl⟩ := h
    exact ((continuous_const.inner hΦ.1.1).congr fun x ↦ (hl x).symm).measurable
  rw [hspan, ← and_iff_right_of_imp hmeas]
  refine and_congr_right fun hf ↦ ?_
  rw [hΦ.1.2.2] at hD ⊢
  simp [forall_integral_eq_zero_iff_exists_inner hm hf, hD]

variable {𝓧 V : Type*} [Finite 𝓧] [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

/-- **The span is the orthogonal of the hypothesis on a finite sample space** [Cle24, Lemma 10]. -/
theorem lemma_10 (hΦ : IsProperConstraint H Φ) :
    constraintSpan Φ = {f | ∀ P ∈ H, ∫ x, f x ∂P = 0} := by
  ext f
  rw [hΦ.mem_constraintSpan_iff]
  exact and_iff_right (measurable_of_finite f)

end Clerico2024Optimal
