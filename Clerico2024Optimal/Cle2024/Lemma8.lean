/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.ForLMLExplore.EValues.ConstraintNull.CountableMixture

/-!
# Lemma 8: a fully supported member

A finitely constrained hypothesis is properly constrained exactly when one of its members has
support the whole space [Cle24, Lemma 8].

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

/-- **Properly constrained hypotheses have a fully supported member** [Cle24, Lemma 8]. -/
theorem lemma_8 (hΦ : IsConstraint H Φ) :
    IsProperlyConstrained H ↔ ∃ P ∈ H, P.support = univ := by
  borelize V
  have := hΦ.nonempty
  have hm := hΦ.1.measurable
  rw [hΦ.isProperlyConstrained_iff, hΦ.2.2,
    exists_mem_meanNull_support_eq_univ_iff hm (convex_singleton 0)]
  refine ⟨fun h ↦ h ▸ dense_univ, fun h ↦ ?_⟩
  -- the points charged by `H` form a closed set, the preimage of an affine subspace
  have hclosed : IsClosed (effectiveDomain (meanNull Φ {0})) := by
    rw [← preimage_meanSpan hm (convex_singleton 0)]
    exact (AffineSubspace.isClosed_of_finiteDimensional _).preimage hΦ.1
  exact hclosed.closure_eq ▸ h.closure_eq

end Clerico2024Optimal
