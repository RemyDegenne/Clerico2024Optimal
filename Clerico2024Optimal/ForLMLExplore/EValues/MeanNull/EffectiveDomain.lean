/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.MeanNull.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
import LMLExplore.Analysis.Convex.Face
import LMLExplore.Analysis.Convex.Integral
import LMLExplore.Analysis.Convex.Intrinsic
import LMLExplore.MeasureTheory.Measure.Convex
import LMLExplore.MeasureTheory.Measure.Weighted

/-!
# The points charged by the null of a mean, and the faces of the convex hull of the values

Let `Φ : 𝓧 → V` be a measurable statistic with values in a finite-dimensional real normed space, and
let `C` be the convex hull of its range. The null `ProbabilityTheory.meanNull Φ S` is the set of
the probability measures under which `Φ` is integrable with mean in `S`, and its effective domain is
the set of the points that some member charges. This file describes the effective domain through the
faces of `C`.

A point `x` is charged by a member of mean `m` exactly when `m` lies in an open segment from `Φ x`
to a point of `C`, that is when `Φ x` is in the smallest face of `C` containing `m`. So the
effective domain is the preimage under `Φ` of the smallest extreme subset of `C` that contains `S ∩
C`, and, when `S` is convex, the null charges every point exactly when `S` meets the relative
interior of `C`.

## Main statements

* `ProbabilityTheory.mem_effectiveDomain_meanNull_iff`: `x` is in the effective domain exactly when
  some `m ∈ S` lies in an open segment from `Φ x` to a point of `C`.
* `ProbabilityTheory.exists_sum_smul_dirac_mem_meanNull`: every point of the effective domain is
  charged by a finitely supported member of the null.
* `ProbabilityTheory.effectiveDomain_meanNull_eq_preimage_sInter`: the effective domain is the
  preimage of the smallest extreme subset of `C` that contains `S ∩ C`.
* `ProbabilityTheory.effectiveDomain_meanNull_eq_univ_iff`: for a convex set `S`, the null charges
  every point exactly when `S` meets the relative interior of `C`.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
* [Cle26b] E. Clerico, *Sequential testing of conditionally constrained hypotheses*,
  arXiv:2606.06769v2.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 V : Type*} [MeasurableSpace 𝓧] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {Φ : 𝓧 → V} {S : Set V} {x : 𝓧}

open Classical in
/-- The sum against the weights `a δ_x + b w`, where `w` is carried by the finite set `t`. -/
private theorem sum_insert_ite_add_smul {α E : Type*} [AddCommGroup E] [Module ℝ E] (x : α)
    (t : Finset α) (a b : ℝ) (w : α → ℝ) (f : α → E) :
    ∑ y ∈ insert x t, ((if y = x then a else 0) + b * if y ∈ t then w y else 0) • f y =
      a • f x + b • ∑ y ∈ t, w y • f y := by
  simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, mul_smul, ← Finset.smul_sum]
  rw [Finset.sum_ite_eq' _ _ fun y ↦ a • f y, ite_eq_left (Finset.mem_insert_self x t),
    Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert x t)]

/-- If `m` lies in an open segment from `Φ x` to a point of the convex hull of the range of `Φ`,
then some finitely supported probability measure charges `x` and gives `Φ` the mean `m`. -/
private theorem exists_sum_smul_dirac_of_mem_openSegment (hΦ : StronglyMeasurable Φ) {m z : V}
    (hz : z ∈ convexHull ℝ (range Φ)) (hm : m ∈ openSegment ℝ (Φ x) z) :
    ∃ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞), ∑ y ∈ s, p y • Measure.dirac y ∈ meanNull Φ {m} ∧
      x ∈ s ∧ p x ≠ 0 := by
  classical
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hm
  rw [convexHull_range_eq_exists_affineCombination] at hz
  obtain ⟨t, w, hw0, hw1, rfl⟩ := hz
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  -- the weights of the mixture of the Dirac mass at `x` and of the law with weights `w`
  set q : 𝓧 → ℝ := fun y ↦ (if y = x then a else 0) + b * (if y ∈ t then w y else 0) with hq
  have hq0 (y : 𝓧) : 0 ≤ q y := by
    have : 0 ≤ if y ∈ t then w y else 0 := by split_ifs with h <;> simp [*]
    have : 0 ≤ if y = x then a else 0 := by split_ifs <;> simp [ha.le]
    positivity
  have hqx : 0 < q x := by
    have : 0 ≤ if x ∈ t then w x else 0 := by split_ifs with h <;> simp [*]
    simp only [hq, ite_true]
    positivity
  refine ⟨insert x t, fun y ↦ ENNReal.ofReal (q y), ?_, Finset.mem_insert_self x t, by simpa⟩
  have hq1 : ∑ y : ↥(insert x t), q y = 1 := by
    rw [Finset.sum_coe_sort _ q]
    have h := sum_insert_ite_add_smul x t a b w fun _ ↦ (1 : ℝ)
    simpa only [smul_eq_mul, mul_one, hw1, hab] using h
  rw [← Finset.sum_coe_sort (insert x t) fun y ↦ ENNReal.ofReal (q y) • Measure.dirac y]
  refine mem_meanNull_iff.2 ⟨LMLExplore.isProbabilityMeasure_sum_smul_dirac
    (fun y : ↥(insert x t) ↦ hq0 y) hq1 _,
    integrable_finsetSum_measure.2 fun y _ ↦
      (integrable_dirac' hΦ (by simp)).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [LMLExplore.integral_sum_smul_dirac (fun y : ↥(insert x t) ↦ hq0 y) hΦ, mem_singleton_iff,
    Finset.sum_coe_sort _ fun y ↦ q y • Φ y, sum_insert_ite_add_smul]

variable [MeasurableSpace V] [OpensMeasurableSpace V]

/-- **The points charged by the null of a mean.** For a measurable statistic `Φ` with values in a
finite-dimensional space and any set `S`, a point `x` is charged by a member of the null of a mean
in `S` exactly when some `m ∈ S` lies in an open segment from `Φ x` to a point of the convex hull of
the range of `Φ`. -/
theorem mem_effectiveDomain_meanNull_iff (hΦ : Measurable Φ) :
    x ∈ effectiveDomain (meanNull Φ S) ↔
      ∃ m ∈ S, ∃ z ∈ convexHull ℝ (range Φ), m ∈ openSegment ℝ (Φ x) z := by
  refine ⟨fun hx ↦ ?_, fun ⟨m, hm, z, hz, hmz⟩ ↦ ?_⟩
  · obtain ⟨μ, hμ, hμx⟩ := mem_effectiveDomain_iff.1 hx
    have := isProbabilityMeasure_of_mem_meanNull hμ
    have hi := integrable_of_mem_meanNull hμ
    have hC := convex_convexHull ℝ (range Φ)
    have hΦC (y : 𝓧) : Φ y ∈ convexHull ℝ (range Φ) := subset_convexHull ℝ _ (mem_range_self y)
    have hm := hC.integral_mem_of_finiteDimensional (ae_of_all μ hΦC) hi
    refine ⟨_, integral_mem_of_mem_meanNull hμ, (hC.sub_mem_faceDirection_iff hm (hΦC x)).1 ?_⟩
    -- `μ` is carried by the preimage of the smallest face of its mean, which contains `x`
    have hface := (hC.isLeast_setOf_sub_mem_faceDirection hm).1
    have hae := hC.ae_mem_of_integral_mem_of_isExtreme (ae_of_all μ hΦC) hi hface.1 hface.2
    by_contra h
    exact hμx (measure_mono_null (singleton_subset_iff.2 fun h' ↦ h h'.2) hae)
  · obtain ⟨s, p, hμ, hxs, hpx⟩ :=
      exists_sum_smul_dirac_of_mem_openSegment hΦ.stronglyMeasurable hz hmz
    refine mem_effectiveDomain_iff.2 ⟨_, meanNull_mono (singleton_subset_iff.2 hm) hμ, fun h ↦ ?_⟩
    simp only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_zero_iff] at h
    simpa [hpx] using h x hxs

/-- **Finitely supported members of the null of a mean** [Cle24, Lemma 5]: for a measurable
statistic `Φ` with values in a finite-dimensional space and any set `S`, every point of the
effective domain of the null of a mean in `S` is charged by a finitely supported member. -/
theorem exists_sum_smul_dirac_mem_meanNull (hΦ : Measurable Φ)
    (hx : x ∈ effectiveDomain (meanNull Φ S)) :
    ∃ (s : Finset 𝓧) (p : 𝓧 → ℝ≥0∞), ∑ y ∈ s, p y • Measure.dirac y ∈ meanNull Φ S ∧
      x ∈ s ∧ p x ≠ 0 := by
  obtain ⟨m, hm, z, hz, hmz⟩ := (mem_effectiveDomain_meanNull_iff hΦ).1 hx
  obtain ⟨s, p, hμ, hxs, hpx⟩ :=
    exists_sum_smul_dirac_of_mem_openSegment hΦ.stronglyMeasurable hz hmz
  exact ⟨s, p, meanNull_mono (singleton_subset_iff.2 hm) hμ, hxs, hpx⟩

/-- **The effective domain is the preimage of the smallest face** [Cle26b, §3]: for a measurable
statistic `Φ` with values in a finite-dimensional space and any set `S`, the points charged by the
null of a mean in `S` are those at which `Φ` takes its value in every extreme subset of the convex
hull `C` of the range of `Φ` that contains `S ∩ C`. -/
theorem effectiveDomain_meanNull_eq_preimage_sInter (hΦ : Measurable Φ) (S : Set V) :
    effectiveDomain (meanNull Φ S) = Φ ⁻¹' ⋂₀ {F | IsExtreme ℝ (convexHull ℝ (range Φ)) F ∧
      S ∩ convexHull ℝ (range Φ) ⊆ F} := by
  set C := convexHull ℝ (range Φ)
  have hC : Convex ℝ C := convex_convexHull ℝ _
  have hΦC (y : 𝓧) : Φ y ∈ C := subset_convexHull ℝ _ (mem_range_self y)
  ext x
  rw [mem_effectiveDomain_meanNull_iff hΦ, mem_preimage, mem_sInter]
  refine ⟨fun ⟨m, hm, z, hz, hmz⟩ F ⟨hF, hSF⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact hF.left_mem_of_mem_openSegment (hΦC x) hz
      (hSF ⟨hm, hC.openSegment_subset (hΦC x) hz hmz⟩) hmz
  -- the union of the smallest faces of the points of `S ∩ C` is extreme
  have hextr : IsExtreme ℝ C (⋃ m : ↥(S ∩ C), {y ∈ C | y - m ∈ hC.faceDirection m.property.2}) :=
    ⟨iUnion_subset fun m ↦ sep_subset _ _, fun y₁ hy₁ y₂ hy₂ y hy hseg ↦ by
      obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨m, (hC.isLeast_setOf_sub_mem_faceDirection
        m.property.2).1.1.left_mem_of_mem_openSegment hy₁ hy₂ hm hseg⟩⟩
  obtain ⟨m, hxm⟩ := mem_iUnion.1
    (h _ ⟨hextr, fun m hm ↦ mem_iUnion.2 ⟨⟨m, hm⟩, hm.2, by simp⟩⟩)
  exact ⟨m, m.property.1, (hC.sub_mem_faceDirection_iff m.property.2 (hΦC x)).1 hxm.2⟩

/-- If the null of a mean in a convex set `S` is not empty, the mean of `Φ` under some member lies
in the relative interior of the convex hull of the values of `Φ` on the effective domain. -/
theorem exists_mem_meanNull_integral_mem_intrinsicInterior (hΦ : Measurable Φ) (hS : Convex ℝ S)
    (hne : (meanNull Φ S).Nonempty) :
    ∃ μ ∈ meanNull Φ S,
      ∫ x, Φ x ∂μ ∈ intrinsicInterior ℝ (convexHull ℝ (Φ '' effectiveDomain (meanNull Φ S))) := by
  set D := effectiveDomain (meanNull Φ S)
  have hΦD (x : 𝓧) (hx : x ∈ D) : Φ x ∈ convexHull ℝ (Φ '' D) :=
    subset_convexHull ℝ _ (mem_image_of_mem Φ hx)
  have hC := convex_convexHull ℝ (Φ '' D)
  obtain ⟨ν, hν⟩ := hne
  have := isProbabilityMeasure_of_mem_meanNull hν
  obtain ⟨x₀, hx₀⟩ := (ae_mem_effectiveDomain_of_mem_meanNull hΦ hν).exists
  have hCne : (convexHull ℝ (Φ '' D)).Nonempty := ⟨Φ x₀, hΦD x₀ hx₀⟩
  -- a point `y` of the relative interior is an affine combination of the values of `Φ` at the
  -- points of a finite set `t`, and a member `μ` of the null charges these points
  obtain ⟨y, hy⟩ := (intrinsicInterior_nonempty hC).2 hCne
  obtain ⟨t, w, htD, hw, hyw⟩ := eq_affineCombination_of_mem_affineSpan_image
    (convexHull_subset_affineSpan _ (intrinsicInterior_subset hy))
  obtain ⟨μ, hμ, hμt⟩ := (convex_meanNull (Φ := Φ) hS).exists_mem_forall_measure_ne_zero ⟨ν, hν⟩
    (A := fun i ↦ {i}) fun i hi ↦ mem_effectiveDomain_iff.1 (htD hi)
  have := isProbabilityMeasure_of_mem_meanNull hμ
  have hi := integrable_of_mem_meanNull hμ
  refine ⟨μ, hμ, by_contra fun hm ↦ ?_⟩
  -- otherwise a functional `f` is at most its value at the mean of `μ`, and smaller somewhere; it
  -- is equal to this value almost surely under `μ`, hence on `t`, at `y` and on the whole convex
  -- hull
  obtain ⟨f, hf, z, hz, hlt⟩ := (hC.notMem_intrinsicInterior_iff hCne).1 hm
  have hfμ : ∀ᵐ x ∂μ, f (Φ x) = f (∫ x, Φ x ∂μ) := by
    refine (integral_eq_iff_of_ae_le (f.integrable_comp hi) (integrable_const _)
      ((ae_mem_effectiveDomain_of_mem_meanNull hΦ hμ).mono fun x hx ↦ hf _ (hΦD x hx))).1 ?_
    simpa using f.integral_comp_comm hi
  have hft (i : 𝓧) (hit : i ∈ t) : f (Φ i) = f (∫ x, Φ x ∂μ) := by
    by_contra h
    exact hμt i hit (measure_mono_null (singleton_subset_iff.2 h) hfμ)
  have hfy : f y = f (∫ x, Φ x ∂μ) := by
    rw [hyw, Finset.affineCombination_eq_linear_combination _ _ _ hw, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [hft i hi], ← Finset.sum_mul, hw, one_mul]
  exact hlt.ne ((LMLExplore.eq_of_forall_le_of_mem_intrinsicInterior
    (g := (f : V →ₗ[ℝ] ℝ).toAffineMap) (fun z hz ↦ (hf z hz).trans_eq hfy.symm) hy
    (subset_affineSpan ℝ _ hz)).trans hfy)

/-- **When the null of a mean charges every point** [Cle24, Lemma 4]: for a measurable statistic `Φ`
with values in a finite-dimensional space, on a nonempty measurable space, and a convex set `S`,
closed or not, the null of a mean in `S` charges every point exactly when `S` meets the relative
interior of the convex hull of the range of `Φ`. -/
theorem effectiveDomain_meanNull_eq_univ_iff [Nonempty 𝓧] (hΦ : Measurable Φ) (hS : Convex ℝ S) :
    effectiveDomain (meanNull Φ S) = univ ↔
      (S ∩ intrinsicInterior ℝ (convexHull ℝ (range Φ))).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hmS, hm⟩ ↦ eq_univ_of_forall fun x ↦ ?_⟩
  · obtain ⟨μ, hμ, -⟩ := mem_effectiveDomain_iff.1 (h ▸ mem_univ (Classical.arbitrary 𝓧))
    obtain ⟨ν, hν, hνm⟩ := exists_mem_meanNull_integral_mem_intrinsicInterior hΦ hS ⟨μ, hμ⟩
    rw [h, image_univ] at hνm
    exact ⟨_, integral_mem_of_mem_meanNull hν, hνm⟩
  · exact (mem_effectiveDomain_meanNull_iff hΦ).2 ⟨m, hmS,
      ((convex_convexHull ℝ _).mem_intrinsicInterior_iff.1 hm).2 _
        (subset_convexHull ℝ _ (mem_range_self x))⟩

end ProbabilityTheory
