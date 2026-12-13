/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs

/-!
# Lemma 16: minimal constraints and compact parameter sets

For a properly constrained hypothesis, a constraint is minimal exactly when `Λ_Φ` is compact, and
exactly when `Λ_{Φ|S⋆}` is compact for some finite matching set `S⋆`; then `Λ_{Φ|S}` is compact for
every `S ⊇ S⋆`, and every closed `S ⊇ S⋆` is a matching set [Cle24, Lemma 16].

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

/-- **Minimal constraints and compact parameter sets** [Cle24, Lemma 16]. -/
theorem lemma_16 (hH : IsProperlyConstrained H) (hΦ : IsConstraint H Φ) :
    (IsMinimalConstraint H Φ ↔ IsCompact (dualParams Φ univ)) ∧
    (IsMinimalConstraint H Φ ↔
      ∃ S : Finset 𝓧, IsMatchingSet H S ∧ IsCompact (dualParams Φ S)) ∧
    ∀ S₀ : Finset 𝓧, IsMatchingSet H S₀ → IsCompact (dualParams Φ S₀) →
      ∀ S : Set 𝓧, ↑S₀ ⊆ S → IsCompact (dualParams Φ S) ∧ (IsClosed S → IsMatchingSet H S) := by
  sorry

end Clerico2024Optimal
