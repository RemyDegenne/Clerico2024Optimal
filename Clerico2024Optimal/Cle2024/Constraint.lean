/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
public import Clerico2024Optimal.ForLMLExplore.Analysis.Convex.Polar
import Clerico2024Optimal.ForLMLExplore.EValues.MeanNull.EffectiveDomain

/-!
# Constraints: isometries, the points charged by the hypothesis, and the parameter sets

Facts on the constraints of Definition 5 of [Cle24] that several proofs share. Composing a
constraint with a linear isometry gives a constraint for the same hypothesis, proper exactly when
the original one is, so the values of a constraint may be read in any orthonormal basis. And a
constraint is proper exactly when its hypothesis charges every point, a condition on the hypothesis
alone. The parameter set `dualParams Φ S` is the one-sided polar of `Φ '' S`, which gives its
properties from those of polars.

## Main statements

* `isConstraint_comp_iff`, `isProperConstraint_comp_iff`: composition with a linear isometry.
* `IsProperConstraint.isProperlyConstrained`: a hypothesis with a proper constraint valued in any
  finite-dimensional inner product space is properly constrained.
* `IsConstraint.isProperConstraint_iff`: a constraint is proper exactly when its hypothesis charges
  every point [Cle24, Lemma 4].
* `dualParams_eq_oneSidedPolar`: the parameter set `Λ_{Φ|S}` is the one-sided polar of `Φ '' S`.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V W : Type*} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {H : Set (Measure 𝓧)} {Φ : 𝓧 → V}

/-- The parameter set `Λ_{Φ|S}` is the one-sided polar of the values of `Φ` on `S`. -/
lemma dualParams_eq_oneSidedPolar {𝓧 : Type*} (Φ : 𝓧 → V) (S : Set 𝓧) :
    dualParams Φ S = (innerₗ V).oneSidedPolar (Φ '' S) := by
  ext l
  simp [dualParams, LinearMap.mem_oneSidedPolar_iff, real_inner_comm l]

omit [TopologicalSpace 𝓧] in
/-- A linear isometry does not change the null of a mean equal to `0`. -/
lemma meanNull_comp_linearIsometry [CompleteSpace V] [CompleteSpace W] (L : V →ₗᵢ[ℝ] W)
    (Φ : 𝓧 → V) : meanNull (L ∘ Φ) {0} = meanNull Φ {0} := by
  ext μ
  have hint : Integrable (L ∘ Φ) μ ↔ Integrable Φ μ :=
    LipschitzWith.integrable_comp_iff_of_antilipschitz L.lipschitzWith L.antilipschitzWith
      L.map_zero
  simp only [mem_meanNull_iff, hint, mem_singleton_iff, Function.comp_apply,
    L.integral_comp_comm, map_eq_zero_iff L L.injective]

/-- Composing with a linear isometry does not change which hypothesis a function constrains. -/
lemma isConstraint_comp_iff [CompleteSpace V] [CompleteSpace W] (L : V →ₗᵢ[ℝ] W) :
    IsConstraint H (L ∘ Φ) ↔ IsConstraint H Φ := by
  rw [IsConstraint, IsConstraint, meanNull_comp_linearIsometry, L.comp_continuous_iff]

/-- Composing with a linear isometry does not change whether a function is a proper constraint. -/
lemma isProperConstraint_comp_iff [CompleteSpace V] [CompleteSpace W] (L : V →ₗᵢ[ℝ] W) :
    IsProperConstraint H (L ∘ Φ) ↔ IsProperConstraint H Φ := by
  have h : convexHull ℝ (range (L ∘ Φ)) = L.toAffineIsometry '' convexHull ℝ (range Φ) := by
    rw [range_comp]
    exact (L.toLinearMap.image_convexHull (range Φ)).symm
  rw [IsProperConstraint, IsProperConstraint, isConstraint_comp_iff, h,
    AffineIsometry.intrinsicInterior_image, ← L.map_zero]
  exact and_congr_right fun _ ↦ L.injective.mem_set_image

/-- A minimal constraint is proper. -/
lemma IsMinimalConstraint.isProperConstraint (hΦ : IsMinimalConstraint H Φ) :
    IsProperConstraint H Φ :=
  ⟨hΦ.1, interior_subset_intrinsicInterior hΦ.2⟩

/-- The sample space of a constrained hypothesis is not empty. -/
lemma IsConstraint.nonempty (hΦ : IsConstraint H Φ) : Nonempty 𝓧 := by
  obtain ⟨-, ⟨μ, hμ⟩, hH⟩ := hΦ
  have := isProbabilityMeasure_of_mem_meanNull (hH ▸ hμ)
  exact nonempty_of_isProbabilityMeasure μ

variable [FiniteDimensional ℝ V]

/-- A hypothesis with a proper constraint valued in a finite-dimensional inner product space is
properly constrained: the constraint can be read in an orthonormal basis. -/
lemma IsProperConstraint.isProperlyConstrained (hΦ : IsProperConstraint H Φ) :
    IsProperlyConstrained H := by
  have := FiniteDimensional.completeSpace ℝ V
  exact ⟨_, _, (isProperConstraint_comp_iff
    (stdOrthonormalBasis ℝ V).repr.toLinearIsometry).2 hΦ⟩

/-- A constraint is proper exactly when its hypothesis charges every point [Cle24, Lemma 4]. -/
lemma IsConstraint.isProperConstraint_iff [OpensMeasurableSpace 𝓧] (hΦ : IsConstraint H Φ) :
    IsProperConstraint H Φ ↔ effectiveDomain H = univ := by
  borelize V
  have := hΦ.nonempty
  rw [IsProperConstraint, and_iff_right hΦ, hΦ.2.2,
    effectiveDomain_meanNull_eq_univ_iff hΦ.1.measurable (convex_singleton 0)]
  simp

/-- A hypothesis with a constraint is properly constrained exactly when it charges every point. -/
lemma IsConstraint.isProperlyConstrained_iff [OpensMeasurableSpace 𝓧] (hΦ : IsConstraint H Φ) :
    IsProperlyConstrained H ↔ effectiveDomain H = univ :=
  ⟨fun ⟨_, _, hΨ⟩ ↦ hΨ.1.isProperConstraint_iff.1 hΨ,
    fun h ↦ (hΦ.isProperConstraint_iff.2 h).isProperlyConstrained⟩

end Clerico2024Optimal
