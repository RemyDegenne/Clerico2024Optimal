/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.ForLMLExplore.Analysis.Convex.Polar
import LMLExplore.Analysis.Convex.Intrinsic

/-!
# Lemma 6: minimal constraints have independent components

A proper constraint is minimal exactly when its components are linearly independent functions,
that is, when `⟪l, Φ⟫ = 0` only for `l = 0` [Cle24, Lemma 6].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

/-- **Minimal constraints have linearly independent components** [Cle24, Lemma 6]. -/
theorem lemma_6 (hΦ : IsProperConstraint H Φ) :
    IsMinimalConstraint H Φ ↔ ∀ l : V, (∀ x, ⟪l, Φ x⟫ = 0) → l = 0 := by
  have := FiniteDimensional.completeSpace ℝ V
  have hC := convex_convexHull ℝ (range Φ)
  have hΦC (x : 𝓧) : Φ x ∈ convexHull ℝ (range Φ) := subset_convexHull ℝ _ (mem_range_self x)
  refine ⟨fun h l hl ↦ ?_, fun h ↦ ⟨hΦ.1, by_contra fun h0 ↦ ?_⟩⟩
  · -- the convex hull is in the hyperplane orthogonal to `l` and contains a multiple of `l`
    have hl' (y : V) (hy : y ∈ convexHull ℝ (range Φ)) : ⟪l, y⟫ = 0 :=
      convexHull_min (t := {y | ⟪l, y⟫ = 0}) (range_subset_iff.2 hl)
        (convex_hyperplane (innerₗ V l).isLinear 0) hy
    have hlim : Tendsto (fun t : ℝ ↦ t • l) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ ↦ t • l := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht, ht0⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 h.2)).and
      self_mem_nhdsWithin).exists
    have := hl' _ ht
    rw [inner_smul_right, mul_eq_zero] at this
    exact inner_self_eq_zero.1 (this.resolve_left (ne_of_gt ht0))
  · -- a supporting functional at `0` vanishes on the convex hull
    obtain ⟨f, hf0, hf⟩ := hC.exists_ne_zero_forall_le_of_notMem_interior
      ⟨0, intrinsicInterior_subset hΦ.2⟩ h0
    refine hf0 ((InnerProductSpace.toDual ℝ V).symm.map_eq_zero_iff.1 (h _ fun x ↦ ?_))
    rw [InnerProductSpace.toDual_symm_apply, ← map_zero f]
    exact LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior
      (g := (f : V →ₗ[ℝ] ℝ).toAffineMap) hf hΦ.2 (subset_affineSpan ℝ _ (hΦC x))

end Clerico2024Optimal
