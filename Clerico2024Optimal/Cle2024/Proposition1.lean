/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
public import Mathlib.Probability.Independence.Basic

import LMLExplore.EValues.TestSupermartingale.SequentialNull
import LMLExplore.Probability.Martingale.ExactVille
import LMLExplore.Probability.Process.Filtration

/-!
# Proposition 1: validity of the testing game

In the testing game, a player chooses at each round `t` an e-variable `E t s` for `H` from the past
observations `s`, and earns the factor `E t s (X t)`; the observations are independent draws from a
member `P` of `H`. With probability at least `1 - δ`, the accumulated wealth
`∏_{t < T} E_t(X_t)` stays at most `1 / δ` for every `T` [Cle24, Proposition 1]: the paper states it
for the cumulative reward `∑ log E_t(X_t) ≤ log (1 / δ)`, which is the same event. The paper takes
`δ ∈ (0, 1)` and e-variables finite everywhere; the statement allows every `δ` and e-variables with
values in `[0, ∞]`.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Validity of the testing game** [Cle24, Proposition 1], by Ville's inequality. -/
theorem proposition_1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Set (Measure 𝓧)} {P : Measure 𝓧} (hP : P ∈ H) {X : ℕ → Ω → 𝓧}
    (hX : ∀ t, Measurable (X t)) (hind : iIndepFun X μ) (hlaw : ∀ t, μ.map (X t) = P)
    {E : (t : ℕ) → (Fin t → 𝓧) → 𝓧 → ℝ≥0∞}
    (hEm : ∀ t, Measurable fun p : (Fin t → 𝓧) × 𝓧 ↦ E t p.1 p.2) (hE : ∀ t s, IsEVar (E t s) H)
    (δ : ℝ≥0∞) :
    1 - δ ≤ μ {ω | ∀ T, ∏ t ∈ Finset.range T, E t (fun i ↦ X i ω) (X t ω) ≤ δ⁻¹} := by
  -- the law of independent draws belongs to the sequential null, for which the wealth is a test
  -- supermartingale
  let ℱ := Filtration.naturalLT X hX
  have hμ : μ ∈ sequentialNull (fun _ _ ↦ H) X ℱ :=
    mem_sequentialNull_of_indep (fun t ↦ (hX t).aemeasurable) (Filtration.indep_naturalLT hX hind)
      fun t ↦ .of_forall fun _ ↦ (hlaw t).symm ▸ hP
  have hpast (t : ℕ) : Measurable[ℱ t] fun ω (i : Fin t) ↦ X i ω :=
    letI := ℱ t; .of_eval fun i ↦ Filtration.measurable_naturalLT hX i.isLt
  have hM := isTestSupermartingale_prod_sequentialNull (ℱ := ℱ)
    (r := fun t ω ↦ E t fun i ↦ X i ω) (fun t ↦ Filtration.measurable_naturalLT hX t.lt_succ_self)
    (fun t ↦ (hEm t).comp (((hpast t).comp measurable_fst).prodMk measurable_snd))
    fun t ω ↦ hE t _
  -- Ville's inequality
  rw [tsub_le_iff_right, ← measure_univ (μ := μ)]
  refine (measure_mono fun ω _ ↦ ?_).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl (hM.measure_exists_inv_le_le hμ δ)))
  rcases em (∃ T, δ⁻¹ ≤ ∏ t ∈ Finset.range T, E t (fun i ↦ X i ω) (X t ω)) with h | h
  · exact .inr h
  · exact .inl fun T ↦ (not_le.1 fun hT ↦ h ⟨T, hT⟩).le

end Clerico2024Optimal
