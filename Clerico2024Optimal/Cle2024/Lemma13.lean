/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 13: unions of matching sets

For a properly constrained hypothesis, the union of two matching sets is a matching set, so every
finite union is, and every finite set is contained in a finite matching set [Cle24, Lemma 13].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] {H : Set (Measure 𝓧)}

/-- **Unions of matching sets** [Cle24, Lemma 13]. -/
theorem lemma_13 (hH : IsProperlyConstrained H) :
    (∀ S₁ S₂ : Set 𝓧, IsMatchingSet H S₁ → IsMatchingSet H S₂ → IsMatchingSet H (S₁ ∪ S₂)) ∧
    ∀ F : Finset 𝓧, ∃ G : Finset 𝓧, F ⊆ G ∧ IsMatchingSet H G := by
  sorry

end Clerico2024Optimal
