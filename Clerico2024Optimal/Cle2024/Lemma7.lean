/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 7: minimal constraints exist

Every properly constrained hypothesis has a minimal constraint [Cle24, Lemma 7].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)}

/-- **Every properly constrained hypothesis has a minimal constraint** [Cle24, Lemma 7]. -/
theorem lemma_7 (hH : IsProperlyConstrained H) :
    ∃ (m : ℕ) (Φ : 𝓧 → EuclideanSpace ℝ (Fin m)), IsMinimalConstraint H Φ := by
  sorry

end Clerico2024Optimal
