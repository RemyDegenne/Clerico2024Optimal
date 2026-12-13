/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 11: compatible sets and restrictions

A closed set `S` is compatible with a finitely constrained hypothesis exactly when `0` is in the
convex hull of `Φ(S)`; the restriction `H_S` is then finitely constrained on `S`, with the
restriction of `Φ` as a constraint [Cle24, Lemma 11].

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

/-- **Compatible sets and restrictions** [Cle24, Lemma 11]. -/
theorem lemma_11 (hΦ : IsConstraint H Φ) {S : Set 𝓧} (hS : IsClosed S) :
    (IsCompatibleSet H S ↔ (0 : V) ∈ convexHull ℝ (Φ '' S)) ∧
    (IsCompatibleSet H S → IsConstraint (restrictHyp H S) fun x : S ↦ Φ x) := by
  sorry

end Clerico2024Optimal
