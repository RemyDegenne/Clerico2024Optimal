/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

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
  sorry

end Clerico2024Optimal
