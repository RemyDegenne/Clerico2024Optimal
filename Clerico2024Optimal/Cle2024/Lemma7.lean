/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Constraint
import Clerico2024Optimal.Cle2024.Lemma6

/-!
# Lemma 7: minimal constraints exist

Every properly constrained hypothesis has a minimal constraint [Cle24, Lemma 7].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [TopologicalSpace 𝓧] [MeasurableSpace 𝓧] {H : Set (Measure 𝓧)}

/-- **Every properly constrained hypothesis has a minimal constraint** [Cle24, Lemma 7]. -/
theorem lemma_7 (hH : IsProperlyConstrained H) :
    ∃ (m : ℕ) (Φ : 𝓧 → EuclideanSpace ℝ (Fin m)), IsMinimalConstraint H Φ := by
  obtain ⟨m, Φ, hΦ⟩ := hH
  -- `Ψ` is `Φ` read in an orthonormal basis of the span `W` of its values
  set W := Submodule.span ℝ (range Φ)
  set e := (stdOrthonormalBasis ℝ W).repr
  set Ψ := fun x ↦ e ⟨Φ x, Submodule.subset_span (mem_range_self x)⟩ with hΨ
  have hΦΨ : W.subtypeₗᵢ.comp e.symm.toLinearIsometry ∘ Ψ = Φ := by
    ext1 x
    simp [hΨ]
  have hprop : IsProperConstraint H Ψ := by
    rwa [← isProperConstraint_comp_iff (W.subtypeₗᵢ.comp e.symm.toLinearIsometry), hΦΨ]
  refine ⟨_, Ψ, (lemma_6 hprop).2 fun l hl ↦ ?_⟩
  -- `e.symm l` is in `W` and orthogonal to `W`
  have horth : (e.symm l : EuclideanSpace ℝ (Fin m)) ∈ Wᗮ := by
    refine (Submodule.mem_orthogonal' _ _).2 fun y hy ↦ ?_
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, rfl⟩ := hy
      rw [← hl x, hΨ, ← e.symm.inner_map_map, e.symm_apply_apply, Submodule.coe_inner]
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
    | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
  have h0 : (e.symm l : EuclideanSpace ℝ (Fin m)) = 0 :=
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal' _ _).1 horth _ (e.symm l).property)
  exact e.symm.map_eq_zero_iff.1 (Subtype.ext h0)

end Clerico2024Optimal
