/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 18: restricting to the supports

For a finitely constrained hypothesis, the union `X₀` of the supports of its members is closed, and
the hypothesis is properly constrained on `X₀` [Cle24, Lemma 18].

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

/-- **A finitely constrained hypothesis is properly constrained on the union of the supports**
[Cle24, Lemma 18]. -/
theorem lemma_18 (hΦ : IsConstraint H Φ) :
    IsClosed (⋃ P ∈ H, P.support) ∧
      IsProperlyConstrained (restrictHyp H (⋃ P ∈ H, P.support)) := by
  sorry

end Clerico2024Optimal
