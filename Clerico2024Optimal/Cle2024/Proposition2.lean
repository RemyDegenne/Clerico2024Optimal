/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Clerico2024Optimal.Cle2024.Lemma1
import Clerico2024Optimal.ForLMLExplore.EValues.Examples.NoMinimalCompleteClass

/-!
# Proposition 2: a hypothesis with no optimal e-class

On `[0, 1]`, the hypothesis made of the laws with an atom of mass at least `1 / 2` at `0` and of the
uniform law charges every point, but has no optimal e-class [Cle24, Proposition 2]. The proof shows
more than the paper's: the constant `1` is the only maximal e-variable
(`ProbabilityTheory.isAdmissibleEVar_halfDiracNull_iff`).

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

/-- **A hypothesis with no optimal e-class** [Cle24, Proposition 2]. -/
theorem proposition_2 :
    ¬ ∃ 𝒞, IsOptimalEClass
      ({P : Measure unitInterval | IsProbabilityMeasure P ∧ 1 / 2 ≤ P {0}} ∪ {volume}) 𝒞 := by
  set H : Set (Measure unitInterval) :=
    {P | IsProbabilityMeasure P ∧ 1 / 2 ≤ P {0}} ∪ {volume}
  -- the hypothesis contains the uniform law and the laws `(δ 0 + δ x) / 2`
  have h_sub : halfDiracNull 0 volume ⊆ H := by
    intro P hP
    rcases mem_halfDiracNull_iff.1 hP with rfl | ⟨x, rfl⟩
    · exact .inr rfl
    · exact .inl ⟨⟨by simp [ENNReal.inv_two_add_inv_two]⟩,
        by simp [Measure.dirac_apply_of_mem (mem_singleton (0 : unitInterval))]⟩
  have h_dom : effectiveDomain H = univ :=
    univ_subset_iff.1 (effectiveDomain_halfDiracNull.ge.trans (effectiveDomain_mono h_sub))
  rw [exists_isOptimalEClass_iff h_dom]
  refine not_exists_isMinimalCompleteClass_of_halfDiracNull_subset h_sub ?_
  rintro P (⟨hP, hP₀⟩ | rfl)
  exacts [.inr ⟨prob_le_one, by simpa using hP₀⟩, .inl rfl]

end Clerico2024Optimal
