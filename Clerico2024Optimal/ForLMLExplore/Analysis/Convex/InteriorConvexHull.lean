/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.Normed.Affine.Convex
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Interior of a convex hull and finitely many points

In a finite-dimensional normed space, a point interior to the convex hull of a set `s` is interior
to the convex hull of finitely many points of `s`, and a compact set of such points is contained in
the interior of the convex hull of finitely many points of `s`. This is the qualitative form of
Steinitz's theorem, which bounds the number of points needed for one point by twice the dimension.

## Main statements

* `exists_finset_subset_interior_convexHull`: the statement for a compact set.
* `exists_finset_mem_interior_convexHull`: the statement for a point.
-/

public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s K : Set E}

/-- In finite dimension, a compact set contained in the interior of the convex hull of `s` is
contained in the interior of the convex hull of finitely many points of `s`. -/
theorem exists_finset_subset_interior_convexHull (hK : IsCompact K)
    (hKs : K ⊆ interior (convexHull ℝ s)) :
    ∃ t : Finset E, ↑t ⊆ s ∧ K ⊆ interior (convexHull ℝ (t : Set E)) := by
  classical
  -- a polytope `convexHull ℝ u` between the convex hull of `K` and that of `s`
  have hKs' : convexHull ℝ s ∈ nhdsSet (convexHull ℝ K) :=
    subset_interior_iff_mem_nhdsSet.1
      (convexHull_min hKs (convex_convexHull ℝ s).interior)
  obtain ⟨u, hKu, hus⟩ :=
    (convex_convexHull ℝ K).exists_subset_interior_convexHull_finset_of_isCompact hK.convexHull hKs'
  -- each vertex of the polytope is in the convex hull of finitely many points of `s`
  have hvert (y : E) (hy : y ∈ u) : ∃ t : Finset E, ↑t ⊆ s ∧ y ∈ convexHull ℝ (t : Set E) := by
    have h := hus (subset_convexHull ℝ _ hy)
    rw [convexHull_eq_union_convexHull_finite_subsets] at h
    simpa using h
  choose! t hts hyt using hvert
  refine ⟨u.biUnion t, by simpa using hts, (subset_convexHull ℝ K).trans (hKu.trans ?_)⟩
  refine interior_mono (convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _))
  exact convexHull_mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t hy)) (hyt y hy)

/-- In finite dimension, a point interior to the convex hull of `s` is interior to the convex hull
of finitely many points of `s`. -/
theorem exists_finset_mem_interior_convexHull {x : E} (hx : x ∈ interior (convexHull ℝ s)) :
    ∃ t : Finset E, ↑t ⊆ s ∧ x ∈ interior (convexHull ℝ (t : Set E)) := by
  simpa using exists_finset_subset_interior_convexHull isCompact_singleton
    (singleton_subset_iff.2 hx)
