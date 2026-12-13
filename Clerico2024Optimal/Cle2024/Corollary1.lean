/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Corollary 1: an uncharged point excludes an optimal e-class

If a point `x₀` is charged by no member of `H`, there is no optimal e-class [Cle24, Corollary 1].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]

/-- **An uncharged point excludes an optimal e-class** [Cle24, Corollary 1]. -/
theorem corollary_1 {H : Set (Measure 𝓧)} {x₀ : 𝓧} (hx₀ : ⨆ P ∈ H, P {x₀} = 0) :
    ¬ ∃ 𝒞, IsOptimalEClass H 𝒞 := by
  sorry

end Clerico2024Optimal
