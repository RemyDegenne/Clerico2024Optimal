/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Proposition 6: loosely constrained hypotheses

Let `H` be the hypothesis with tight constraint `Φ` (`∫ Φ = 0`) and slack constraints `Ψ i`
(`∫ Ψ i ≥ 0`), all continuous, and assume it properly loosely constrained: `0` is in the relative
interior of the convex hull of the values of `(Φ, Ψ)` [Cle24, Definition 10]. Then the optimal
e-class exists and is the set of the nonnegative functions `1 - ⟪l, Φ⟫ - ∑ i, k i Ψ i` with
`k ≥ 0` [Cle24, Proposition 6]. The paper's slack constraints take values in `ℝ^{m''}`; here they
are indexed by a finite type.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [MetricSpace 𝓧] [ProperSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The optimal e-class of a properly loosely constrained hypothesis** [Cle24, Proposition 6]. -/
theorem proposition_6 {ι : Type*} [Fintype ι] {Φ : 𝓧 → V} {Ψ : ι → 𝓧 → ℝ} (hΦ : Continuous Φ)
    (hΨ : ∀ i, Continuous (Ψ i))
    (hproper : (0 : V × (ι → ℝ)) ∈
      intrinsicInterior ℝ (convexHull ℝ (range fun x ↦ (Φ x, fun i ↦ Ψ i x)))) :
    IsOptimalEClass (looseNull Φ Ψ) (looseDualEClass Φ Ψ) := by
  sorry

end Clerico2024Optimal
