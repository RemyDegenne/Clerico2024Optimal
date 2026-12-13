/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Restriction
import LMLExplore.Analysis.Convex.Integral

/-!
# Lemma 11: compatible sets and restrictions

A closed set `S` is compatible with a finitely constrained hypothesis exactly when `0` is in the
convex hull of `Φ(S)`; the restriction `H_S` is then finitely constrained on `S`, with the
restriction of `Φ` as a constraint [Cle24, Lemma 11].

The means of `Φ` under the laws carried by `S` are the points of the convex hull of `Φ(S)`
(LMLExplore's `MeasureTheory.mem_convexHull_range_iff`), and a closed set carries the support of a
measure exactly when it carries the measure.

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

omit [BorelSpace 𝓧] in
/-- A set that contains the support of a measure carries the measure. -/
lemma measure_compl_eq_zero_of_support_subset {P : Measure 𝓧} {S : Set 𝓧} (hPS : P.support ⊆ S) :
    P Sᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 hPS) Measure.measure_compl_support

/-- **Compatible sets and restrictions** [Cle24, Lemma 11]. -/
theorem lemma_11 (hΦ : IsConstraint H Φ) {S : Set 𝓧} (hS : IsClosed S) :
    (IsCompatibleSet H S ↔ (0 : V) ∈ convexHull ℝ (Φ '' S)) ∧
    (IsCompatibleSet H S → IsConstraint (restrictHyp H S) fun x : S ↦ Φ x) := by
  borelize V
  refine ⟨⟨fun ⟨_, P, hP, hPS⟩ ↦ ?_, fun h0 ↦ ?_⟩, fun ⟨_, P, hP, hPS⟩ ↦
    hΦ.restrictHyp hS.measurableSet hP (measure_compl_eq_zero_of_support_subset hPS)⟩
  · -- the mean of `Φ` under a law carried by `S` is in the convex hull of `Φ(S)`
    rw [hΦ.2.2] at hP
    have := isProbabilityMeasure_of_mem_meanNull hP
    rw [← mem_singleton_iff.1 (integral_mem_of_mem_meanNull hP)]
    refine (convex_convexHull ℝ _).integral_mem_of_finiteDimensional ?_
      (integrable_of_mem_meanNull hP)
    filter_upwards [mem_ae_iff.2 (measure_compl_eq_zero_of_support_subset hPS)] with x hx
      using subset_convexHull ℝ _ (mem_image_of_mem Φ hx)
  · -- `0` is the mean of `Φ` under a law on `S`, whose image in `𝓧` is a member of `H`
    have hm := hΦ.1.measurable.stronglyMeasurable
    have hmS : StronglyMeasurable fun x : S ↦ Φ x := hm.comp_measurable measurable_subtypeVal
    rw [image_eq_range, mem_convexHull_range_iff hmS] at h0
    obtain ⟨Q, hQ, hQi, hQ0⟩ := h0
    have hQH : Q ∈ restrictHyp H S := by
      rw [hΦ.2.2, restrictHyp_meanNull hm]
      exact mem_meanNull_iff.2 ⟨hQ, hQi, hQ0⟩
    refine ⟨hS, _, mem_restrictHyp_iff.1 hQH, Measure.support_subset_of_isClosed hS ?_⟩
    rw [mem_ae_iff, Measure.map_apply measurable_subtypeVal hS.measurableSet.compl]
    simp

end Clerico2024Optimal
