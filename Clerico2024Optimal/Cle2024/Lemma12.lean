/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.Cle2024.Lemma11
import Clerico2024Optimal.Cle2024.Lemma8
import Clerico2024Optimal.Cle2024.Restriction
import TauCeti.MeasureTheory.Measure.Support

/-!
# Lemma 12: matching sets

For a properly constrained hypothesis, a compatible set is a matching set exactly when the
restriction of the hypothesis to it is properly constrained [Cle24, Lemma 12].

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

/-- **Matching sets are those with a properly constrained restriction** [Cle24, Lemma 12]. -/
theorem lemma_12 (hH : IsProperlyConstrained H) {S : Set 𝓧} (hS : IsCompatibleSet H S) :
    IsMatchingSet H S ↔ IsProperlyConstrained (restrictHyp H S) := by
  obtain ⟨m, Φ, hΦ, -⟩ := hH
  have := ProperSpace.of_isClosed hS.1
  -- the restriction is properly constrained when it has a fully supported member
  rw [lemma_8 ((lemma_11 hΦ hS.1).2 hS)]
  refine ⟨fun ⟨_, P, hP, hPS⟩ ↦ ?_, fun ⟨Q, hQ, hQS⟩ ↦ ⟨hS.1, _, hQ, ?_⟩⟩
  · obtain ⟨Q, hQ, hQP, -⟩ := exists_mem_restrictHyp_map_eq hS.1.measurableSet hP
      (measure_compl_eq_zero_of_support_subset hPS.subset)
    refine ⟨Q, hQ, ?_⟩
    rw [← hQP, Measure.support_map_eq_closure_image Q Measure.support_mem_ae continuous_subtypeVal,
      (hS.1.isClosedMap_subtypeVal _ Measure.isClosed_support).closure_eq] at hPS
    exact Subtype.val_injective.image_injective (by rw [hPS, image_univ, Subtype.range_coe])
  · rw [Measure.support_map_eq_closure_range Q hQS continuous_subtypeVal, Subtype.range_coe,
      hS.1.closure_eq]

end Clerico2024Optimal
