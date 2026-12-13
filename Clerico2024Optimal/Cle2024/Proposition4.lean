/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Clerico2024Optimal.Cle2024.Defs
import Clerico2024Optimal.Cle2024.DualEClass

/-!
# Proposition 4: optimality on a finite sample space

On a finite sample space, the dual e-class of a proper constraint is the optimal e-class
[Cle24, Proposition 4]. The proof is that of the general case, Theorem 1 of [Cle24], which comes
from a complete class theorem (`IsProperConstraint.isOptimalEClass_dualEClass`).

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

variable {𝓧 V : Type*} [Finite 𝓧] [MetricSpace 𝓧] [MeasurableSpace 𝓧] [BorelSpace 𝓧]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {H : Set (Measure 𝓧)}
  {Φ : 𝓧 → V}

-- The statement keeps the hypotheses of [Cle24], which the proof does not all use.
set_option linter.unusedSectionVars false in
/-- **The dual e-class is optimal on a finite sample space** [Cle24, Proposition 4]. The proof does
not use that `𝓧` is finite. -/
@[nolint unusedArguments]
theorem proposition_4 (hΦ : IsProperConstraint H Φ) : IsOptimalEClass H (dualEClass Φ) :=
  hΦ.isOptimalEClass_dualEClass

end Clerico2024Optimal
