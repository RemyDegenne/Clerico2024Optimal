/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Polar
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# One-sided polars

For a pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ` of real vector spaces and a set `s` in `E`, the one-sided
polar `B.oneSidedPolar s` is the set of the `y : F` with `B x y ≤ 1` for every `x ∈ s`. This is the
polar of convex analysis [Roc70, §14], also called the real polar. Mathlib's `LinearMap.polar` is
the absolute polar, defined by `‖B x y‖ ≤ 1`: the two agree on symmetric sets, and the absolute
polar is smaller in general. The one-sided polar of a cone is its polar cone.

Two pairings matter most. For `(topDualPairing ℝ E).flip` the polar of a set of a topological vector
space is a set of continuous linear functionals, and for `innerₗ E` the polar of a set of a real
inner product space is a set of vectors.

## Main definitions

* `LinearMap.oneSidedPolar B s`: the set of the `y` with `B x y ≤ 1` for every `x ∈ s`.

## Main statements

* `LinearMap.convex_oneSidedPolar`, `LinearMap.isClosed_oneSidedPolar`: the one-sided polar is
  convex, and closed for every topology that makes the maps `B x` continuous.
* `LinearMap.oneSidedPolar_iUnion`: the polar of a union is the intersection of the polars.
* `LinearMap.oneSidedPolar_convexHull`, `LinearMap.oneSidedPolar_closure`,
  `LinearMap.oneSidedPolar_insert_zero`: a set, its convex hull, its closure and its union with
  `{0}` have the same one-sided polar.
* `LinearMap.oneSidedPolar_eq_polar`: for a symmetric set it is the absolute polar.
* `LinearMap.oneSidedPolar_eq_of_smul_mem`: for a cone it is the polar cone.
* `oneSidedPolar_oneSidedPolar_topDualPairing`, `oneSidedPolar_oneSidedPolar_innerₗ`: the
  **one-sided bipolar theorem** [Roc70, Theorem 14.5], in a locally convex space and in a Hilbert
  space: the bipolar of `s` is the closed convex hull of `s ∪ {0}`.
* `isBounded_oneSidedPolar_topDualPairing`, `isBounded_oneSidedPolar_innerₗ`: the polar is bounded
  when `0` is interior to the closed convex hull.
* `isCompact_oneSidedPolar_topDualPairing_iff`, `isCompact_oneSidedPolar_innerₗ_iff`: in finite
  dimension, the polar of a nonempty set is compact exactly when `0` is interior to the convex hull
  of the set [Roc70, Corollary 14.5.1].

## References

* [Roc70] R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
-/

@[expose] public section

open Set Bornology
open scoped Topology RealInnerProductSpace

namespace LinearMap

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {s t : Set E} {y : F}

/-- The **one-sided polar** of a set `s` for a pairing `B` of real vector spaces: the set of the `y`
with `B x y ≤ 1` for every `x ∈ s` [Roc70, §14]. Mathlib's `LinearMap.polar` is the absolute polar,
defined by `‖B x y‖ ≤ 1`. -/
def oneSidedPolar (s : Set E) : Set F :=
  {y | ∀ x ∈ s, B x y ≤ 1}

/-- Membership in the one-sided polar. -/
theorem mem_oneSidedPolar_iff : y ∈ B.oneSidedPolar s ↔ ∀ x ∈ s, B x y ≤ 1 :=
  Iff.rfl

/-- The one-sided polar is an intersection of half-spaces. -/
theorem oneSidedPolar_eq_iInter (s : Set E) : B.oneSidedPolar s = ⋂ x ∈ s, {y | B x y ≤ 1} := by
  ext
  simp [mem_oneSidedPolar_iff]

/-- The one-sided polar contains `0`. -/
@[simp]
theorem zero_mem_oneSidedPolar (s : Set E) : 0 ∈ B.oneSidedPolar s :=
  fun _ _ ↦ by simp

/-- The one-sided polar is not empty. -/
theorem oneSidedPolar_nonempty (s : Set E) : (B.oneSidedPolar s).Nonempty :=
  ⟨0, B.zero_mem_oneSidedPolar s⟩

/-- The one-sided polar is convex. -/
theorem convex_oneSidedPolar (s : Set E) : Convex ℝ (B.oneSidedPolar s) := by
  rw [oneSidedPolar_eq_iInter]
  exact convex_iInter₂ fun x _ ↦ convex_halfSpace_le (B x).isLinear 1

/-- The one-sided polar is closed for every topology that makes the maps `B x`, for `x ∈ s`,
continuous, in particular for the weak topology of the pairing. -/
theorem isClosed_oneSidedPolar [TopologicalSpace F] (hB : ∀ x ∈ s, Continuous (B x)) :
    IsClosed (B.oneSidedPolar s) := by
  rw [oneSidedPolar_eq_iInter]
  exact isClosed_biInter fun x hx ↦ isClosed_le (hB x hx) continuous_const

/-- The one-sided polars of `B` and of `B.flip` form an antitone Galois connection. -/
theorem oneSidedPolar_gc : GaloisConnection (OrderDual.toDual ∘ B.oneSidedPolar)
    (B.flip.oneSidedPolar ∘ OrderDual.ofDual) :=
  fun _ _ ↦ ⟨fun h _ hx _ hy ↦ h hy _ hx, fun h _ hx _ hy ↦ h hy _ hx⟩

/-- A larger set has a smaller one-sided polar. -/
theorem oneSidedPolar_antitone : Antitone B.oneSidedPolar :=
  B.oneSidedPolar_gc.monotone_l

/-- The one-sided polar of a union is the intersection of the one-sided polars. -/
@[simp]
theorem oneSidedPolar_iUnion {ι : Sort*} (s : ι → Set E) :
    B.oneSidedPolar (⋃ i, s i) = ⋂ i, B.oneSidedPolar (s i) :=
  B.oneSidedPolar_gc.l_iSup

/-- The one-sided polar of the union of two sets is the intersection of their one-sided polars. -/
@[simp]
theorem oneSidedPolar_union (s t : Set E) :
    B.oneSidedPolar (s ∪ t) = B.oneSidedPolar s ∩ B.oneSidedPolar t :=
  B.oneSidedPolar_gc.l_sup

/-- The one-sided polar of the empty set is the whole space. -/
@[simp]
theorem oneSidedPolar_empty : B.oneSidedPolar ∅ = univ :=
  B.oneSidedPolar_gc.l_bot

/-- The one-sided polar of a point is a half-space. -/
@[simp]
theorem oneSidedPolar_singleton (x : E) : B.oneSidedPolar {x} = {y | B x y ≤ 1} := by
  ext
  simp [mem_oneSidedPolar_iff]

/-- A set is contained in its one-sided bipolar. -/
theorem subset_oneSidedPolar_oneSidedPolar (s : Set E) :
    s ⊆ B.flip.oneSidedPolar (B.oneSidedPolar s) :=
  B.oneSidedPolar_gc.le_u_l s

/-- A set and its one-sided bipolar have the same one-sided polar. -/
@[simp]
theorem oneSidedPolar_oneSidedPolar_oneSidedPolar (s : Set E) :
    B.oneSidedPolar (B.flip.oneSidedPolar (B.oneSidedPolar s)) = B.oneSidedPolar s :=
  B.oneSidedPolar_gc.l_u_l_eq_l s

/-- Adding `0` to a set does not change its one-sided polar. -/
@[simp]
theorem oneSidedPolar_insert_zero (s : Set E) :
    B.oneSidedPolar (insert 0 s) = B.oneSidedPolar s := by
  ext
  simp [mem_oneSidedPolar_iff]

/-- A set and its convex hull have the same one-sided polar. -/
@[simp]
theorem oneSidedPolar_convexHull (s : Set E) :
    B.oneSidedPolar (convexHull ℝ s) = B.oneSidedPolar s :=
  (B.oneSidedPolar_antitone (subset_convexHull ℝ s)).antisymm fun y hy ↦
    convexHull_min (t := {x | B x y ≤ 1}) hy (convex_halfSpace_le (B.flip y).isLinear 1)

/-- For a topology that makes the maps `x ↦ B x y` continuous, a set and its closure have the same
one-sided polar. -/
theorem oneSidedPolar_closure [TopologicalSpace E] (hB : ∀ y, Continuous fun x ↦ B x y)
    (s : Set E) : B.oneSidedPolar (closure s) = B.oneSidedPolar s :=
  (B.oneSidedPolar_antitone subset_closure).antisymm fun y hy ↦
    closure_minimal (t := {x | B x y ≤ 1}) hy (isClosed_le (hB y) continuous_const)

/-- The absolute polar is contained in the one-sided polar. -/
theorem polar_subset_oneSidedPolar (s : Set E) : B.polar s ⊆ B.oneSidedPolar s :=
  fun _ hy x hx ↦ (le_abs_self _).trans (hy x hx)

/-- The one-sided polar of a symmetric set, in particular of a balanced set, is its absolute
polar. -/
theorem oneSidedPolar_eq_polar (hs : ∀ x ∈ s, -x ∈ s) : B.oneSidedPolar s = B.polar s := by
  refine subset_antisymm (fun y hy x hx ↦ ?_) (B.polar_subset_oneSidedPolar s)
  rw [Real.norm_eq_abs, abs_le']
  exact ⟨hy x hx, by simpa using hy _ (hs x hx)⟩

/-- The one-sided polar of a cone is its polar cone. -/
theorem oneSidedPolar_eq_of_smul_mem (hs : ∀ x ∈ s, ∀ c : ℝ, 0 < c → c • x ∈ s) :
    B.oneSidedPolar s = {y | ∀ x ∈ s, B x y ≤ 0} := by
  refine subset_antisymm (fun y hy x hx ↦ ?_) fun y hy x hx ↦ (hy x hx).trans zero_le_one
  by_contra! h
  have h2 := hy _ (hs x hx (2 * (B x y)⁻¹) (by positivity))
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ h.ne'] at h2
  norm_num at h2

end LinearMap

/-! ### Continuous linear functionals -/

section Dual

/-- **The one-sided bipolar theorem** [Roc70, Theorem 14.5]: in a locally convex space, the
one-sided bipolar of a set `s` is the closed convex hull of `s ∪ {0}`. -/
theorem oneSidedPolar_oneSidedPolar_topDualPairing {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (s : Set E) : (topDualPairing ℝ E).oneSidedPolar ((topDualPairing ℝ E).flip.oneSidedPolar s) =
      closure (convexHull ℝ (insert 0 s)) := by
  refine subset_antisymm (fun x hx ↦ ?_) (closure_minimal (convexHull_min ?_ ?_) ?_)
  · by_contra hxs
    obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (insert 0 s)).closure isClosed_closure hxs
    have hmem (y : E) (hy : y ∈ insert 0 s) : f y < u :=
      hfu y (subset_closure (subset_convexHull ℝ _ hy))
    have hu : 0 < u := by simpa using hmem 0 (mem_insert _ _)
    -- the functional `u⁻¹ • f` is in the polar of `s`, and is larger than `1` at `x`
    have h : u⁻¹ * f x ≤ 1 := hx (u⁻¹ • f) fun y hy ↦ by
      have := hmem y (mem_insert_of_mem _ hy)
      simpa [inv_mul_le_iff₀ hu] using this.le
    rw [inv_mul_le_iff₀ hu, mul_one] at h
    exact h.not_gt hux
  · exact insert_subset (LinearMap.zero_mem_oneSidedPolar _ _)
      (LinearMap.subset_oneSidedPolar_oneSidedPolar (topDualPairing ℝ E).flip s)
  · exact LinearMap.convex_oneSidedPolar _ _
  · exact LinearMap.isClosed_oneSidedPolar _ fun f _ ↦ f.continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- In a normed space, the one-sided polar of a set is bounded when `0` is interior to the closed
convex hull of the set. -/
theorem isBounded_oneSidedPolar_topDualPairing (hs : 0 ∈ interior (closure (convexHull ℝ s))) :
    IsBounded ((topDualPairing ℝ E).flip.oneSidedPolar s) := by
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hs)
  refine (NormedSpace.isBounded_polar_of_mem_nhds_zero ℝ
    (Metric.ball_mem_nhds (0 : E) hr)).subset ?_
  rw [← LinearMap.oneSidedPolar_convexHull,
    ← LinearMap.oneSidedPolar_closure _ fun f ↦ f.continuous, StrongDual.polar,
    ← LinearMap.oneSidedPolar_eq_polar _ fun x hx ↦ by simpa using hx]
  exact LinearMap.oneSidedPolar_antitone _ hrs

/-- In finite dimension, a point `x` that is not interior to a nonempty convex set has a nonzero
supporting functional: one that is at most its value at `x` on the set. The set may have an empty
interior. -/
theorem Convex.exists_ne_zero_forall_le_of_notMem_interior [FiniteDimensional ℝ E]
    (hs : Convex ℝ s) (hne : s.Nonempty) {x : E} (hx : x ∉ interior s) :
    ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ s, f y ≤ f x := by
  rcases (interior s).eq_empty_or_nonempty with h | h
  swap
  · exact geometric_hahn_banach_of_nonempty_interior_point hs hx h
  -- the direction of the affine span is a proper subspace, on which some `g ≠ 0` vanishes
  have hlt : vectorSpan ℝ s < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, ← AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ E E hne, ← hs.interior_nonempty_iff_affineSpan_eq_top, h]
    exact not_nonempty_empty
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨z, hz⟩ := hne
  set f := g.toContinuousLinearMap with hf
  have hf0 : f ≠ 0 := fun h ↦ hg0 (by ext y; simpa [hf] using congr($h y))
  have hfz (y : E) (hy : y ∈ s) : f y = f z := by
    have := hg (vsub_mem_vectorSpan ℝ hy hz)
    simpa [hf, sub_eq_zero] using this
  rcases le_total (f z) (f x) with h | h
  · exact ⟨f, hf0, fun y hy ↦ (hfz y hy).trans_le h⟩
  · exact ⟨-f, neg_ne_zero.2 hf0, fun y hy ↦ by simpa [hfz y hy] using h⟩

/-- **Compactness of the one-sided polar** [Roc70, Corollary 14.5.1]: in finite dimension, the
one-sided polar of a nonempty set, closed or not, is compact exactly when `0` is interior to the
convex hull of the set. -/
theorem isCompact_oneSidedPolar_topDualPairing_iff [FiniteDimensional ℝ E] (hs : s.Nonempty) :
    IsCompact ((topDualPairing ℝ E).flip.oneSidedPolar s) ↔ 0 ∈ interior (convexHull ℝ s) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra h0
    obtain ⟨f, hf0, hf⟩ := (convex_convexHull ℝ s).exists_ne_zero_forall_le_of_notMem_interior
      (hs.mono (subset_convexHull ℝ s)) h0
    -- the polar contains the half-line of the nonnegative multiples of `f`
    obtain ⟨C, hC⟩ := h.isBounded.exists_norm_le
    have hmem (n : ℕ) : (n : ℝ) • f ∈ (topDualPairing ℝ E).flip.oneSidedPolar s := fun x hx ↦ by
      have h1 : f x ≤ 0 := by simpa using hf x (subset_convexHull ℝ s hx)
      have h2 : (n : ℝ) * f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg h1
      simpa using h2.trans zero_le_one
    obtain ⟨n, hn⟩ := exists_nat_gt (C / ‖f‖)
    have hfn := hC _ (hmem n)
    rw [norm_smul, Real.norm_natCast] at hfn
    exact hfn.not_gt ((div_lt_iff₀ (norm_pos_iff.2 hf0)).1 hn)
  · exact Metric.isCompact_of_isClosed_isBounded
      (LinearMap.isClosed_oneSidedPolar _ fun x _ ↦ by
        change Continuous fun f : StrongDual ℝ E ↦ f x
        fun_prop)
      (isBounded_oneSidedPolar_topDualPairing (interior_mono subset_closure h))

end Dual

/-! ### Inner product spaces -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : Set E}

/-- The one-sided polar of a set of a Hilbert space is, up to the Riesz isometry, its one-sided
polar in the dual. -/
theorem preimage_toDual_oneSidedPolar [CompleteSpace E] (s : Set E) :
    InnerProductSpace.toDual ℝ E ⁻¹' (topDualPairing ℝ E).flip.oneSidedPolar s =
      (innerₗ E).oneSidedPolar s := by
  ext l
  simp [LinearMap.mem_oneSidedPolar_iff, real_inner_comm l]

/-- **The one-sided bipolar theorem in a Hilbert space** [Roc70, Theorem 14.5]: the one-sided
bipolar of a set `s` is the closed convex hull of `s ∪ {0}`. -/
theorem oneSidedPolar_oneSidedPolar_innerₗ [CompleteSpace E] (s : Set E) :
    (innerₗ E).oneSidedPolar ((innerₗ E).oneSidedPolar s) =
      closure (convexHull ℝ (insert 0 s)) := by
  rw [← oneSidedPolar_oneSidedPolar_topDualPairing, ← preimage_toDual_oneSidedPolar s]
  ext x
  simp only [LinearMap.mem_oneSidedPolar_iff, mem_preimage]
  refine ⟨fun h f hf ↦ ?_, fun h l hl ↦ h (InnerProductSpace.toDual ℝ E l) hl⟩
  obtain ⟨l, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
  exact h l hf

/-- In an inner product space, the one-sided polar of a set is bounded when `0` is interior to the
closed convex hull of the set. -/
theorem isBounded_oneSidedPolar_innerₗ (hs : 0 ∈ interior (closure (convexHull ℝ s))) :
    IsBounded ((innerₗ E).oneSidedPolar s) := by
  obtain ⟨C, hC⟩ := (isBounded_oneSidedPolar_topDualPairing hs).exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨C, fun l hl ↦ ?_⟩
  rw [← innerSL_apply_norm (𝕜 := ℝ) l]
  exact hC _ fun x hx ↦ by simpa [real_inner_comm l] using hl x hx

/-- **Compactness of the one-sided polar in an inner product space** [Roc70, Corollary 14.5.1]: in
finite dimension, the one-sided polar of a nonempty set, closed or not, is compact exactly when `0`
is interior to the convex hull of the set. -/
theorem isCompact_oneSidedPolar_innerₗ_iff [FiniteDimensional ℝ E] (hs : s.Nonempty) :
    IsCompact ((innerₗ E).oneSidedPolar s) ↔ 0 ∈ interior (convexHull ℝ s) := by
  have := FiniteDimensional.completeSpace ℝ E
  rw [← isCompact_oneSidedPolar_topDualPairing_iff hs, ← preimage_toDual_oneSidedPolar]
  exact (InnerProductSpace.toDual ℝ E).toHomeomorph.isCompact_preimage

end Inner
