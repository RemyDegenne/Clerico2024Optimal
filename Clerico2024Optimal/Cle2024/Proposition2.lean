/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Proposition 2: a hypothesis with no optimal e-class

On `[0, 1]`, the hypothesis made of the laws with an atom of mass at least `1 / 2` at `0` and of the
uniform law charges every point, but has no optimal e-class [Cle24, Proposition 2].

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
  sorry

end Clerico2024Optimal
