/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 5: finitely supported members

For a properly constrained hypothesis, every point is in the support of a member with finite support
[Cle24, Lemma 5].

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

/-- **Every point is charged by a finitely supported member** [Cle24, Lemma 5]. -/
theorem lemma_5 (hH : IsProperlyConstrained H) (x : 𝓧) :
    ∃ P ∈ H, P.support.Finite ∧ x ∈ P.support := by
  sorry

end Clerico2024Optimal
