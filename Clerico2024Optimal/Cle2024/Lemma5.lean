/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.ForLMLExplore.EValues.MeanNull.EffectiveDomain

/-!
# Lemma 5: finitely supported members

For a properly constrained hypothesis, every point is in the support of a member with finite support
[Cle24, Lemma 5].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

/-- **Every point is charged by a finitely supported member** [Cle24, Lemma 5]. -/
theorem lemma_5 (hH : IsProperlyConstrained H) (x : 𝓧) :
    ∃ P ∈ H, P.support.Finite ∧ x ∈ P.support := by
  obtain ⟨m, Φ, hΦ⟩ := hH
  borelize (EuclideanSpace ℝ (Fin m))
  have hx : x ∈ effectiveDomain H := hΦ.1.isProperConstraint_iff.1 hΦ ▸ mem_univ x
  rw [hΦ.1.2.2] at hx ⊢
  obtain ⟨s, p, hP, hxs, hpx⟩ := exists_sum_smul_dirac_mem_meanNull hΦ.1.1.measurable hx
  refine ⟨_, hP, s.finite_toSet.subset ?_, ?_⟩
  · -- the finite set `s` is closed and carries the measure
    refine Measure.support_subset_of_isClosed s.finite_toSet.isClosed ?_
    rw [mem_ae_iff]
    simp +contextual [s.finite_toSet.measurableSet]
  · refine (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_
    refine pos_of_ne_zero fun h ↦ hpx ?_
    have h' := measure_mono_null (singleton_subset_iff.2 (mem_of_mem_nhds hU)) h
    simp only [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_zero_iff] at h'
    simpa using h' x hxs

end Clerico2024Optimal
