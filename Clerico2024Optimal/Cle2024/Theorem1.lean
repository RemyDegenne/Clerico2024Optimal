/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Theorem 1: the dual e-class is optimal

For a properly constrained hypothesis, the dual e-class `{1 - ⟪l, Φ⟫ | l ∈ Λ_Φ}` of a constraint `Φ`
is the optimal e-class [Cle24, Theorem 1]. A constraint of a properly constrained hypothesis is
proper [Cle24, Lemma 4], so the statement assumes a proper constraint.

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

/-- **The dual e-class is the optimal e-class** [Cle24, Theorem 1]. -/
theorem theorem_1 (hΦ : IsProperConstraint H Φ) : IsOptimalEClass H (dualEClass Φ) := by
  sorry

end Clerico2024Optimal
