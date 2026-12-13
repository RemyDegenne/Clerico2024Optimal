/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.Cle2024.Lemma5

/-!
# Lemma 13: unions of matching sets

For a properly constrained hypothesis, the union of two matching sets is a matching set, so every
finite union is, and every finite set is contained in a finite matching set [Cle24, Lemma 13].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧] {H : Set (Measure 𝓧)}

omit [BorelSpace 𝓧] in
/-- The support of a member of a hypothesis is a matching set. -/
lemma isMatchingSet_support {P : Measure 𝓧} (hP : P ∈ H) : IsMatchingSet H P.support :=
  ⟨Measure.isClosed_support, P, hP, rfl⟩

omit [BorelSpace 𝓧] in
/-- The union of two matching sets of a finitely constrained hypothesis is a matching set: it is the
support of the mean of two members. -/
lemma IsConstraint.isMatchingSet_union {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Φ : 𝓧 → V} (hΦ : IsConstraint H Φ) {S₁ S₂ : Set 𝓧} (h₁ : IsMatchingSet H S₁)
    (h₂ : IsMatchingSet H S₂) : IsMatchingSet H (S₁ ∪ S₂) := by
  obtain ⟨hS₁, P₁, hP₁, rfl⟩ := h₁
  obtain ⟨hS₂, P₂, hP₂, rfl⟩ := h₂
  refine ⟨hS₁.union hS₂, (2⁻¹ : ℝ≥0∞) • P₁ + (2⁻¹ : ℝ≥0∞) • P₂, ?_, ?_⟩
  · rw [hΦ.2.2] at hP₁ hP₂ ⊢
    exact convex_meanNull (convex_singleton 0) hP₁ hP₂ zero_le zero_le ENNReal.inv_two_add_inv_two
  · have h (P : Measure 𝓧) : ((2⁻¹ : ℝ≥0∞) • P).support = P.support := by
      ext x
      simp [Measure.mem_support_iff_forall]
    rw [Measure.support_add, h, h]

/-- **Unions of matching sets** [Cle24, Lemma 13]. -/
theorem lemma_13 (hH : IsProperlyConstrained H) :
    (∀ S₁ S₂ : Set 𝓧, IsMatchingSet H S₁ → IsMatchingSet H S₂ → IsMatchingSet H (S₁ ∪ S₂)) ∧
    ∀ F : Finset 𝓧, ∃ G : Finset 𝓧, F ⊆ G ∧ IsMatchingSet H G := by
  classical
  obtain ⟨m, Φ, hΦ⟩ := hH
  have hunion {S₁ S₂ : Set 𝓧} (h₁ : IsMatchingSet H S₁) (h₂ : IsMatchingSet H S₂) :=
    hΦ.1.isMatchingSet_union h₁ h₂
  -- every point is in a finite matching set
  have hpoint (x : 𝓧) : ∃ G : Finset 𝓧, x ∈ G ∧ IsMatchingSet H G := by
    obtain ⟨P, hP, hfin, hx⟩ := lemma_5 ⟨m, Φ, hΦ⟩ x
    exact ⟨hfin.toFinset, by simpa, by simpa using isMatchingSet_support hP⟩
  refine ⟨fun _ _ ↦ hunion, fun F ↦ ?_⟩
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := hΦ.1.nonempty
    obtain ⟨G, -, hG⟩ := hpoint x
    exact ⟨G, Finset.empty_subset G, hG⟩
  | insert x F _ ih =>
    obtain ⟨G, hFG, hG⟩ := ih
    obtain ⟨G', hxG', hG'⟩ := hpoint x
    refine ⟨G' ∪ G, Finset.insert_subset (Finset.mem_union_left _ hxG')
      (hFG.trans Finset.subset_union_right), ?_⟩
    rw [Finset.coe_union]
    exact hunion hG' hG

end Clerico2024Optimal
