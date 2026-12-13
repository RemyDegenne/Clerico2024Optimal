/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import LMLExplore.EValues.MeanNull.Admissible

/-!
# Lemma 9: dual e-variables are maximal

For a proper constraint, every member of the dual e-class is a maximal e-variable [Cle24, Lemma 9].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

/-- **Every dual e-variable is maximal** [Cle24, Lemma 9]. -/
theorem lemma_9 (hΦ : IsProperConstraint H Φ) : ∀ E ∈ dualEClass Φ, IsMaximalEVar H E := by
  rintro _ ⟨l, hl, rfl⟩
  borelize V
  have hm := hΦ.1.1.measurable
  have hD := hΦ.1.isProperConstraint_iff.1 hΦ
  rw [hΦ.1.2.2] at hD
  -- the dual e-variable is the affine e-variable of the bet `-l`
  have hbet : -l ∈ meanBets Φ {0} := mem_meanBets_iff_forall_inner_le.2 fun x _ y hy _ ↦ by
    have := hl x (mem_univ x)
    rw [mem_singleton_iff.1 hy, inner_zero_right, inner_neg_left]
    linarith
  have hE : affineEVar Φ {0} (-l) = fun x ↦ ENNReal.ofReal (1 - ⟪l, Φ x⟫) := by
    ext1 x
    rw [affineEVar_singleton_of_mem hm (hD ▸ mem_univ x), sub_zero, inner_neg_left, sub_eq_add_neg]
  have hmax := Filter.isAdmissible_top_iff.1 (isAdmissible_affineEVar_singleton hm hbet)
  rw [hE, ← hΦ.1.2.2] at hmax
  exact ⟨⟨hmax.1, fun x ↦ ENNReal.ofReal_ne_top⟩, fun E' hE' hle ↦ hmax.2 hE'.1 hle⟩

end Clerico2024Optimal
