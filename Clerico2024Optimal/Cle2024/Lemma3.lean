/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 3: countable sample spaces

On a countable sample space whose points are all charged by members of `H`, the optimal e-class
exists [Cle24, Lemma 3]; the paper's proof is a transfinite construction.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [Countable 𝓧] [MeasurableSpace 𝓧] [MeasurableSingletonClass 𝓧]

/-- **The optimal e-class exists on a countable sample space** [Cle24, Lemma 3]. -/
theorem lemma_3 {H : Set (Measure 𝓧)} (hH : ∀ x, 0 < ⨆ P ∈ H, P {x}) :
    ∃ 𝒞, IsOptimalEClass H 𝒞 := by
  sorry

end Clerico2024Optimal
