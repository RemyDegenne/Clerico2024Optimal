/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Corollary 2: sequential compactness of the dual e-class

For a proper constraint, every sequence in the dual e-class has a subsequence that converges at
every point to a member of the dual e-class [Cle24, Corollary 2].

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

/-- **The dual e-class is sequentially compact for pointwise convergence** [Cle24, Corollary 2]. -/
theorem corollary_2 (hΦ : IsProperConstraint H Φ) {E : ℕ → 𝓧 → ℝ≥0∞}
    (hE : ∀ i, E i ∈ dualEClass Φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ E' ∈ dualEClass Φ, ∀ x, Tendsto (fun i ↦ E (φ i) x) atTop (𝓝 (E' x)) := by
  sorry

end Clerico2024Optimal
