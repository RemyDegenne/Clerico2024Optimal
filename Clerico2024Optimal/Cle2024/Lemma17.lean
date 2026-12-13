/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 17: domination on a countable set

For a proper constraint, every e-variable is below a member of the dual e-class on any given
countable set [Cle24, Lemma 17].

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
  {Φ : 𝓧 → V}

/-- **Domination by a dual e-variable on a countable set** [Cle24, Lemma 17]. -/
theorem lemma_17 (hΦ : IsProperConstraint H Φ) {S : Set 𝓧} (hS : S.Countable) {E : 𝓧 → ℝ≥0∞}
    (hE : E ∈ finiteEVars H) :
    ∃ E' ∈ dualEClass Φ, ∀ x ∈ S, E x ≤ E' x := by
  sorry

end Clerico2024Optimal
