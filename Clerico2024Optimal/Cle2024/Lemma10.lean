/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 10: the span on a finite sample space

On a finite sample space, the span of a constraint of a properly constrained hypothesis is the set
of the functions with mean `0` under every member, the orthogonal of the hypothesis
[Cle24, Lemma 10].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [Finite 𝓧] [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

/-- **The span is the orthogonal of the hypothesis on a finite sample space** [Cle24, Lemma 10]. -/
theorem lemma_10 (hΦ : IsProperConstraint H Φ) :
    constraintSpan Φ = {f | ∀ P ∈ H, ∫ x, f x ∂P = 0} := by
  sorry

end Clerico2024Optimal
