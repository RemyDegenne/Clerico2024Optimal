/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 12: matching sets

For a properly constrained hypothesis, a compatible set is a matching set exactly when the
restriction of the hypothesis to it is properly constrained [Cle24, Lemma 12].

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

/-- **Matching sets are those with a properly constrained restriction** [Cle24, Lemma 12]. -/
theorem lemma_12 (hH : IsProperlyConstrained H) {S : Set 𝓧} (hS : IsCompatibleSet H S) :
    IsMatchingSet H S ↔ IsProperlyConstrained (restrictHyp H S) := by
  sorry

end Clerico2024Optimal
