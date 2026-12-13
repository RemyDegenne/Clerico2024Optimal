/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint

/-!
# Lemma 4: properly constrained hypotheses charge every point

A finitely constrained hypothesis is properly constrained exactly when it charges every point; then
every constraint is proper, and the e-variables are bounded by a common finite function `A ≥ 1`
[Cle24, Lemma 4].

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

/-- **Properly constrained hypotheses charge every point** [Cle24, Lemma 4]. -/
theorem lemma_4 (hΦ : IsConstraint H Φ) :
    (IsProperlyConstrained H ↔ ∀ x, 0 < ⨆ P ∈ H, P {x}) ∧
    (IsProperlyConstrained H → IsProperConstraint H Φ) ∧
    (IsProperlyConstrained H → ∃ A : 𝓧 → ℝ, (∀ x, 1 ≤ A x) ∧
      ∀ E ∈ finiteEVars H, ∀ x, E x ≤ ENNReal.ofReal (A x)) := by
  have hcharge : (∀ x, 0 < ⨆ P ∈ H, P {x}) ↔ effectiveDomain H = univ := by
    simp [eq_univ_iff_forall, mem_effectiveDomain_iff, lt_iSup_iff, pos_iff_ne_zero]
  refine ⟨hΦ.isProperlyConstrained_iff.trans hcharge.symm, fun h ↦ hΦ.isProperConstraint_iff.2
    (hΦ.isProperlyConstrained_iff.1 h), fun h ↦ ?_⟩
  -- a member `P x` of `H` that charges `x` bounds every e-variable at `x` by `1 / P x {x}`
  have hD (x : 𝓧) : ∃ P ∈ H, P {x} ≠ 0 :=
    mem_effectiveDomain_iff.1 (hΦ.isProperlyConstrained_iff.1 h ▸ mem_univ x)
  choose P hP hPx using hD
  have hprob (x : 𝓧) : IsProbabilityMeasure (P x) :=
    isProbabilityMeasure_of_mem_meanNull (hΦ.2.2 ▸ hP x)
  have hA_top (x : 𝓧) : (P x {x})⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (hPx x)
  refine ⟨fun x ↦ (P x {x})⁻¹.toReal, fun x ↦ ?_, fun E hE x ↦ ?_⟩
  · rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (hA_top x) (ENNReal.one_le_inv.2 prob_le_one)
  · rw [ENNReal.ofReal_toReal (hA_top x), ENNReal.le_inv_iff_mul_le]
    calc E x * P x {x} = ∫⁻ y in {x}, E y ∂P x := by rw [lintegral_singleton]
      _ ≤ ∫⁻ y, E y ∂P x := setLIntegral_le_lintegral _ _
      _ ≤ 1 := hE.1.lintegral_le_one (hP x)

end Clerico2024Optimal
