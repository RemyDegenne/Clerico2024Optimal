/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint

/-!
# Lemma 15: the parameter sets are closed

`Λ_{Φ|S}` is closed [Cle24, Lemma 15]. The paper assumes `Φ` continuous, which the statement does
not need: `Λ_{Φ|S}` is an intersection of closed half-spaces.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The parameter sets are closed** [Cle24, Lemma 15]. -/
theorem lemma_15 (Φ : 𝓧 → V) (S : Set 𝓧) : IsClosed (dualParams Φ S) := by
  rw [dualParams_eq_oneSidedPolar]
  exact LinearMap.isClosed_oneSidedPolar _ fun x _ ↦ (innerSL ℝ x).continuous

end Clerico2024Optimal
