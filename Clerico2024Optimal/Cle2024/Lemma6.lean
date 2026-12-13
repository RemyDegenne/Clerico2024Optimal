/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 6: minimal constraints have independent components

A proper constraint is minimal exactly when its components are linearly independent functions,
that is, when `⟪l, Φ⟫ = 0` only for `l = 0` [Cle24, Lemma 6].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

/-- **Minimal constraints have linearly independent components** [Cle24, Lemma 6]. -/
theorem lemma_6 (hΦ : IsProperConstraint H Φ) :
    IsMinimalConstraint H Φ ↔ ∀ l : V, (∀ x, ⟪l, Φ x⟫ = 0) → l = 0 := by
  sorry

end Clerico2024Optimal
