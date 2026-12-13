/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Proposition 3: the span of a constraint

Two constraints of a properly constrained hypothesis span the same functions [Cle24, Proposition 3],
so the dual e-class does not depend on the constraint.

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

/-- **The span of a constraint does not depend on the constraint** [Cle24, Proposition 3]. -/
theorem proposition_3 {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] {Φ' : 𝓧 → V'} (hH : IsProperlyConstrained H) (hΦ : IsConstraint H Φ)
    (hΦ' : IsConstraint H Φ') :
    constraintSpan Φ = constraintSpan Φ' := by
  sorry

end Clerico2024Optimal
