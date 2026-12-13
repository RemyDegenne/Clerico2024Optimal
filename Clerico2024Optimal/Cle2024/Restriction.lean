/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Restriction of a constrained hypothesis to a set of points

The restriction `restrictHyp H S` of a hypothesis `H` to a set `S` is the set of the measures on the
subtype `S` whose image in `𝓧` is in `H` [Cle24, Definition 9]. The members of `H` carried by a
measurable set `S` come from the restriction (`exists_mem_restrictHyp_map_eq`), and the restriction
of a hypothesis with constraint `Φ` has the restriction of `Φ` as a constraint as soon as some
member of `H` is carried by `S` (`IsConstraint.restrictHyp`).

The points charged by a hypothesis with constraint `Φ`, its `effectiveDomain` in LMLExplore, form a
closed set, the union of the supports of the members
(`IsConstraint.iUnion_support_eq_effectiveDomain`), and the restriction to this set charges every
point (`IsConstraint.effectiveDomain_restrictHyp_effectiveDomain`).

## Main statements

* `restrictHyp_meanNull`: the restriction of the null of a mean of `Φ` is the null of a mean of the
  restriction of `Φ`.
* `IsConstraint.restrictHyp`: the restriction of `Φ` is a constraint for the restriction of the
  hypothesis to a measurable set that carries one of its members.
* `IsConstraint.isClosed_effectiveDomain`, `IsConstraint.iUnion_support_eq_effectiveDomain`: the set
  of the charged points is closed, and is the union of the supports of the members.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace Clerico2024Optimal

variable {𝓧 V : Type*} {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {H : Set (Measure 𝓧)} {Φ : 𝓧 → V} {S : Set 𝓧} {P : Measure 𝓧}

/-- Membership in the restriction of a hypothesis. -/
lemma mem_restrictHyp_iff {Q : Measure S} : Q ∈ restrictHyp H S ↔ Q.map (↑) ∈ H := Iff.rfl

/-- A member of a hypothesis carried by a measurable set `S` is the image of a member of the
restriction to `S`, which gives to each point of `S` the same mass. -/
lemma exists_mem_restrictHyp_map_eq (hS : MeasurableSet S) (hP : P ∈ H) (hPS : P Sᶜ = 0) :
    ∃ Q ∈ restrictHyp H S, Q.map (↑) = P ∧ ∀ x : S, Q {x} = P {(x : 𝓧)} := by
  have hmap : (P.comap ((↑) : S → 𝓧)).map (↑) = P := by
    rw [map_comap_subtypeVal hS, Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 hPS)]
  refine ⟨P.comap (↑), mem_restrictHyp_iff.2 (hmap.symm ▸ hP), hmap, fun x ↦ ?_⟩
  rw [(MeasurableEmbedding.subtypeVal hS).comap_apply, image_singleton]

/-- The restriction of the null of a mean of `Φ` in a set is the null of a mean, in the same set, of
the restriction of `Φ`. -/
lemma restrictHyp_meanNull (hΦ : StronglyMeasurable Φ) (T : Set V) (S : Set 𝓧) :
    restrictHyp (meanNull Φ T) S = meanNull (fun x : S ↦ Φ x) T := by
  ext Q
  have hcoe : AEMeasurable ((↑) : S → 𝓧) Q := measurable_subtypeVal.aemeasurable
  simp only [mem_restrictHyp_iff, mem_meanNull_iff, integral_map hcoe hΦ.aestronglyMeasurable,
    integrable_map_measure hΦ.aestronglyMeasurable hcoe, Function.comp_def,
    Measure.isProbabilityMeasure_map_iff hcoe]

section Topology

variable [TopologicalSpace 𝓧]

/-- **The restriction of a constraint is a constraint**, for the restriction of a hypothesis to a
measurable set that carries one of its members: a part of [Cle24, Lemma 11]. -/
lemma IsConstraint.restrictHyp [FiniteDimensional ℝ V] [OpensMeasurableSpace 𝓧]
    (hΦ : IsConstraint H Φ) (hS : MeasurableSet S) (hP : P ∈ H) (hPS : P Sᶜ = 0) :
    IsConstraint (restrictHyp H S) fun x : S ↦ Φ x := by
  borelize V
  obtain ⟨Q, hQ, -⟩ := exists_mem_restrictHyp_map_eq hS hP hPS
  obtain ⟨hΦc, -, rfl⟩ := hΦ
  exact ⟨hΦc.comp continuous_subtypeVal, ⟨Q, hQ⟩,
    restrictHyp_meanNull hΦc.measurable.stronglyMeasurable {0} S⟩

variable [FiniteDimensional ℝ V] [OpensMeasurableSpace 𝓧]

/-- The set of the points charged by a finitely constrained hypothesis is closed. -/
lemma IsConstraint.isClosed_effectiveDomain (hΦ : IsConstraint H Φ) :
    IsClosed (effectiveDomain H) := by
  borelize V
  obtain ⟨hΦc, -, rfl⟩ := hΦ
  rw [← preimage_meanSpan hΦc.measurable (convex_singleton 0)]
  exact (AffineSubspace.isClosed_of_finiteDimensional _).preimage hΦc

/-- Every member of a finitely constrained hypothesis is carried by the set of the charged
points. -/
lemma IsConstraint.measure_compl_effectiveDomain (hΦ : IsConstraint H Φ) (hP : P ∈ H) :
    P (effectiveDomain H)ᶜ = 0 := by
  borelize V
  obtain ⟨hΦc, -, rfl⟩ := hΦ
  exact mem_ae_iff.1 (ae_mem_effectiveDomain_of_mem_meanNull hΦc.measurable hP)

/-- The union of the supports of the members of a finitely constrained hypothesis is the set of the
charged points. -/
lemma IsConstraint.iUnion_support_eq_effectiveDomain (hΦ : IsConstraint H Φ) :
    ⋃ P ∈ H, P.support = effectiveDomain H := by
  refine Subset.antisymm (iUnion₂_subset fun P hP ↦ ?_) fun x hx ↦ ?_
  · exact Measure.support_subset_of_isClosed hΦ.isClosed_effectiveDomain
      (mem_ae_iff.2 (hΦ.measure_compl_effectiveDomain hP))
  · obtain ⟨P, hP, hPx⟩ := mem_effectiveDomain_iff.1 hx
    refine mem_iUnion₂.2 ⟨P, hP, (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_⟩
    exact (pos_iff_ne_zero.2 hPx).trans_le
      (measure_mono (singleton_subset_iff.2 (mem_of_mem_nhds hU)))

/-- The restriction of a finitely constrained hypothesis to the set of the charged points charges
every point. -/
lemma IsConstraint.effectiveDomain_restrictHyp_effectiveDomain (hΦ : IsConstraint H Φ) :
    effectiveDomain (Clerico2024Optimal.restrictHyp H (effectiveDomain H)) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨P, hP, hPx⟩ := mem_effectiveDomain_iff.1 x.property
  obtain ⟨Q, hQ, -, hQx⟩ := exists_mem_restrictHyp_map_eq
    hΦ.isClosed_effectiveDomain.measurableSet hP (hΦ.measure_compl_effectiveDomain hP)
  exact mem_effectiveDomain_iff.2 ⟨Q, hQ, by rwa [hQx]⟩

end Topology

end Clerico2024Optimal
