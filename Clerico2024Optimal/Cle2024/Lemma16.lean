/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.Cle2024.Restriction
import Clerico2024Optimal.ForLMLExplore.Analysis.Convex.InteriorConvexHull
import Clerico2024Optimal.ForLMLExplore.EValues.ConstraintNull.CountableMixture
import Clerico2024Optimal.ForLMLExplore.EValues.MeanNull.EffectiveDomain
import TauCeti.MeasureTheory.Measure.Support

/-!
# Lemma 16: minimal constraints and compact parameter sets

For a properly constrained hypothesis, a constraint is minimal exactly when `Λ_Φ` is compact, and
exactly when `Λ_{Φ|S⋆}` is compact for some finite matching set `S⋆`; then `Λ_{Φ|S}` is compact for
every `S ⊇ S⋆`, and every closed `S ⊇ S⋆` is a matching set [Cle24, Lemma 16].

For a nonempty set `S`, the parameters `Λ_{Φ|S}` form the one-sided polar of `Φ(S)`, compact
exactly when `0` is in the interior of the convex hull of `Φ(S)` (`isCompact_dualParams_iff`). When
`S = 𝓧`, this is minimality. In finite dimension, a point interior to the convex hull of a set is
interior to the convex hull of finitely many of its points, which gives `S⋆`, and a closed `S` with
`0` in the relative interior of the convex hull of `Φ(S)` is a matching set
(`IsConstraint.isMatchingSet_of_mem_intrinsicInterior`).

## Main statements

* `isCompact_dualParams_iff`: compactness of `Λ_{Φ|S}` [Cle24, proof of Lemma 16].
* `IsConstraint.isMatchingSet_of_mem_intrinsicInterior`: a sufficient condition for a closed set to
  be a matching set.
* `lemma_16`: minimal constraints and compact parameter sets [Cle24, Lemma 16].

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

omit [MetricSpace 𝓧] [ProperSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] in
/-- For a nonempty set `S`, the set `Λ_{Φ|S}` is compact exactly when `0` is in the interior of the
convex hull of `Φ(S)` [Cle24, proof of Lemma 16]. -/
lemma isCompact_dualParams_iff {S : Set 𝓧} (hS : S.Nonempty) :
    IsCompact (dualParams Φ S) ↔ (0 : V) ∈ interior (convexHull ℝ (Φ '' S)) := by
  rw [dualParams_eq_oneSidedPolar, isCompact_oneSidedPolar_innerₗ_iff (hS.image Φ)]

omit [ProperSpace 𝓧] in
/-- A closed set `S` is a matching set when `0` is in the relative interior of the convex hull of
`Φ(S)`: the restriction of the hypothesis to `S` then has a fully supported member. -/
lemma IsConstraint.isMatchingSet_of_mem_intrinsicInterior [SecondCountableTopology 𝓧]
    (hΦ : IsConstraint H Φ) {S : Set 𝓧} (hS : IsClosed S)
    (h0 : (0 : V) ∈ intrinsicInterior ℝ (convexHull ℝ (Φ '' S))) : IsMatchingSet H S := by
  borelize V
  have hSne : S.Nonempty :=
    image_nonempty.1 (convexHull_nonempty_iff.1 ⟨0, intrinsicInterior_subset h0⟩)
  have := hSne.to_subtype
  have hΦS : Measurable fun x : S ↦ Φ x := hΦ.1.measurable.comp measurable_subtypeVal
  have hdom : effectiveDomain (meanNull (fun x : S ↦ Φ x) {0}) = univ := by
    rw [effectiveDomain_meanNull_eq_univ_iff hΦS (convex_singleton 0), range_comp' Φ,
      Subtype.range_coe]
    exact ⟨0, mem_singleton 0, h0⟩
  obtain ⟨Q, hQ, hQS⟩ := (exists_mem_meanNull_support_eq_univ_iff hΦS (convex_singleton 0)).2
    (hdom ▸ dense_univ)
  rw [← restrictHyp_meanNull hΦ.1.measurable.stronglyMeasurable, ← hΦ.2.2,
    mem_restrictHyp_iff] at hQ
  refine ⟨hS, _, hQ, ?_⟩
  rw [Measure.support_map_eq_closure_range Q hQS continuous_subtypeVal, Subtype.range_coe,
    hS.closure_eq]

-- The statement keeps the hypotheses of [Cle24], which the proof does not all use.
set_option linter.unusedVariables false in
/-- **Minimal constraints and compact parameter sets** [Cle24, Lemma 16]. The proof does not use
that the hypothesis is properly constrained. -/
@[nolint unusedArguments]
theorem lemma_16 (hH : IsProperlyConstrained H) (hΦ : IsConstraint H Φ) :
    (IsMinimalConstraint H Φ ↔ IsCompact (dualParams Φ univ)) ∧
    (IsMinimalConstraint H Φ ↔
      ∃ S : Finset 𝓧, IsMatchingSet H S ∧ IsCompact (dualParams Φ S)) ∧
    ∀ S₀ : Finset 𝓧, IsMatchingSet H S₀ → IsCompact (dualParams Φ S₀) →
      ∀ S : Set 𝓧, ↑S₀ ⊆ S → IsCompact (dualParams Φ S) ∧ (IsClosed S → IsMatchingSet H S) := by
  classical
  have := hΦ.nonempty
  have hmin : IsMinimalConstraint H Φ ↔ (0 : V) ∈ interior (convexHull ℝ (Φ '' univ)) := by
    rw [image_univ, IsMinimalConstraint, and_iff_right hΦ]
  have hmono {S T : Set 𝓧} (hST : S ⊆ T) :
      interior (convexHull ℝ (Φ '' S)) ⊆ interior (convexHull ℝ (Φ '' T)) :=
    interior_mono (convexHull_mono (image_mono hST))
  have hmatch {S : Set 𝓧} (hS : IsClosed S) (h0 : (0 : V) ∈ interior (convexHull ℝ (Φ '' S))) :
      IsMatchingSet H S :=
    hΦ.isMatchingSet_of_mem_intrinsicInterior hS (interior_subset_intrinsicInterior h0)
  have hne {S : Set 𝓧} (hS : IsMatchingSet H S) : S.Nonempty := by
    obtain ⟨-, P, hP, rfl⟩ := hS
    have := isProbabilityMeasure_of_mem_meanNull (hΦ.2.2 ▸ hP)
    exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero P)
  refine ⟨by rw [hmin, isCompact_dualParams_iff univ_nonempty], ?_, fun S₀ hS₀ hc S hS ↦ ?_⟩
  · rw [hmin]
    refine ⟨fun h ↦ ?_, fun ⟨S, hS, hc⟩ ↦
      hmono (subset_univ _) ((isCompact_dualParams_iff (hne hS)).1 hc)⟩
    -- `0` is interior to the convex hull of the values of `Φ` at finitely many points
    obtain ⟨t, hts, ht⟩ := exists_finset_mem_interior_convexHull h
    obtain ⟨S, -, rfl⟩ := Finset.subset_set_image_iff.1 hts
    rw [Finset.coe_image] at ht
    have hS := hmatch S.finite_toSet.isClosed ht
    exact ⟨S, hS, (isCompact_dualParams_iff (hne hS)).2 ht⟩
  · have h0 := hmono hS ((isCompact_dualParams_iff (hne hS₀)).1 hc)
    exact ⟨(isCompact_dualParams_iff ((hne hS₀).mono hS)).2 h0, fun hcl ↦ hmatch hcl h0⟩

end Clerico2024Optimal
