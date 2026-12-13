/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint

/-!
# Lemma 14: the parameter sets of a union

`Λ_{Φ|S}` of a union is the intersection of the `Λ_{Φ|S_i}` [Cle24, Lemma 14]. The paper states it
for a sequence of sets; the statement holds for any family.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The parameter set of a union is the intersection** [Cle24, Lemma 14]. -/
theorem lemma_14 {ι : Type*} (Φ : 𝓧 → V) (S : ι → Set 𝓧) :
    ⋂ i, dualParams Φ (S i) = dualParams Φ (⋃ i, S i) := by
  simp only [dualParams_eq_oneSidedPolar, image_iUnion, LinearMap.oneSidedPolar_iUnion]

end Clerico2024Optimal
