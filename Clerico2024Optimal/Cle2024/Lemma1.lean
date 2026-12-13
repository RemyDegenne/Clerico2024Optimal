/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 1: maximal e-variables and the optimal e-class

Every majorising e-class contains every maximal e-variable; an optimal e-class exists exactly when
some majorising e-class has only maximal members; and an optimal e-class is the set of the maximal
e-variables, hence unique [Cle24, Lemma 1].

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Maximal e-variables and the optimal e-class** [Cle24, Lemma 1]. -/
theorem lemma_1 (H : Set (Measure 𝓧)) :
    (∀ 𝒞, IsMajorisingEClass H 𝒞 → {E | IsMaximalEVar H E} ⊆ 𝒞) ∧
    ((∃ 𝒞, IsOptimalEClass H 𝒞) ↔ ∃ 𝒞, IsMajorisingEClass H 𝒞 ∧ ∀ E ∈ 𝒞, IsMaximalEVar H E) ∧
    ∀ 𝒞, IsOptimalEClass H 𝒞 → 𝒞 = {E | IsMaximalEVar H E} := by
  sorry

end Clerico2024Optimal
