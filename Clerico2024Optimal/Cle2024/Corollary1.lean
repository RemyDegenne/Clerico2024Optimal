/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

import Clerico2024Optimal.Cle2024.Lemma1

/-!
# Corollary 1: an uncharged point excludes an optimal e-class

If a point `x₀` is charged by no member of `H`, there is no optimal e-class [Cle24, Corollary 1].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]

/-- **An uncharged point excludes an optimal e-class** [Cle24, Corollary 1]. -/
theorem corollary_1 {H : Set (Measure 𝓧)} {x₀ : 𝓧} (hx₀ : ⨆ P ∈ H, P {x₀} = 0) :
    ¬ ∃ 𝒞, IsOptimalEClass H 𝒞 := by
  rintro ⟨𝒞, h𝒞⟩
  have h0 : (0 : 𝓧 → ℝ≥0∞) ∈ finiteEVars H := ⟨isEVar_zero, fun _ ↦ ENNReal.zero_ne_top⟩
  obtain ⟨E, hE, -⟩ := h𝒞.1.exists_eventuallyLE 0 h0
  have hmax : IsMaximalEVar H E := ((lemma_1 H).2.2 𝒞 h𝒞).subset hE
  -- raising `E` by `1` at `x₀` gives an e-variable strictly above `E`
  have hE' : E + ({x₀} : Set 𝓧).indicator 1 ∈ finiteEVars H := by
    refine ⟨hmax.prop.1.congr (hmax.prop.1.measurable.add
      (measurable_one.indicator (measurableSet_singleton x₀))) fun P hP ↦ ?_, fun x ↦ ?_⟩
    · have hP₀ : P {x₀} = 0 := by simp only [ENNReal.iSup_eq_zero] at hx₀; exact hx₀ P hP
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hP₀] with x hx
      simp [indicator_of_notMem hx]
    · by_cases hx : x ∈ ({x₀} : Set 𝓧) <;> simp [hx, hmax.prop.2 x]
  have h := hmax.2 hE' le_self_add x₀
  simp only [Pi.add_apply, indicator_of_mem (mem_singleton x₀), Pi.one_apply] at h
  exact (ENNReal.lt_add_right (hmax.prop.2 x₀) one_ne_zero).not_ge h

end Clerico2024Optimal
