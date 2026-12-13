/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.Lemma4
import Clerico2024Optimal.Cle2024.Restriction

/-!
# Lemma 18: restricting to the supports

For a finitely constrained hypothesis, the union `X₀` of the supports of its members is closed, and
the hypothesis is properly constrained on `X₀` [Cle24, Lemma 18].

The set `X₀` is the set of the points charged by the hypothesis, LMLExplore's `effectiveDomain H`,
which is the preimage by `Φ` of a subspace, hence closed. The restriction of `Φ` is a constraint for
the restriction of the hypothesis to `X₀`, which charges every point of `X₀`, so it is properly
constrained by Lemma 4.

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

-- The statement keeps the hypotheses of [Cle24], which the proof does not all use.
set_option linter.unusedSectionVars false in
/-- **A finitely constrained hypothesis is properly constrained on the union of the supports**
[Cle24, Lemma 18]. The proof does not use that `𝓧` is proper. -/
@[nolint unusedArguments]
theorem lemma_18 (hΦ : IsConstraint H Φ) :
    IsClosed (⋃ P ∈ H, P.support) ∧
      IsProperlyConstrained (restrictHyp H (⋃ P ∈ H, P.support)) := by
  rw [hΦ.iUnion_support_eq_effectiveDomain]
  refine ⟨hΦ.isClosed_effectiveDomain, ?_⟩
  obtain ⟨P, hP⟩ := hΦ.2.1
  have hΦ₀ := hΦ.restrictHyp hΦ.isClosed_effectiveDomain.measurableSet hP
    (hΦ.measure_compl_effectiveDomain hP)
  refine (lemma_4 hΦ₀).1.2 fun x ↦ ?_
  simpa [pos_iff_ne_zero] using
    eq_univ_iff_forall.1 hΦ.effectiveDomain_restrictHyp_effectiveDomain x

end Clerico2024Optimal
