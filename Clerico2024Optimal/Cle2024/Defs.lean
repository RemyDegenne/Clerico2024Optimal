/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.MeanNull.Basic
public import LMLExplore.Order.Filter.CompleteClass
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Optimal e-classes and properly constrained hypotheses

The objects of [Cle24]. A hypothesis is a set `H` of probability measures on a measurable space
`𝓧`. Its e-variables, in the sense of [Cle24, Definition 1], are the e-variables `E : 𝓧 → [0, ∞]`
for `H` (Statlib's `IsEVar`) that are finite everywhere (`finiteEVars H`). An e-class is
**majorising** when every e-variable is below one of its members at every point, **optimal** when
it is majorising and contained in every majorising e-class, and an e-variable is **maximal** when no
e-variable is strictly above it [Cle24, Definitions 3, 4].

A continuous `Φ : 𝓧 → V`, with values in a real inner product space, is a **constraint** for `H`
when `H` is the set of the probability measures under which `Φ` is integrable with mean `0`,
LMLExplore's `meanNull Φ {0}`; it is **proper** when `0` lies in the relative interior of the
convex hull of the values of `Φ`, and **minimal** when it lies in its interior
[Cle24, Definitions 5, 6]. The **dual e-class** of `Φ` is the set of the functions `1 - ⟪l, Φ⟫` that
are nonnegative [Cle24, Definition 7].

## Main definitions

* `finiteEVars H`: the e-variables for `H` that are finite everywhere [Cle24, Definition 1].
* `IsMajorisingEClass H 𝒞`, `IsOptimalEClass H 𝒞`, `IsMaximalEVar H E` [Cle24, Definitions 3, 4].
* `IsConstraint H Φ`, `IsProperConstraint H Φ`, `IsMinimalConstraint H Φ`,
  `IsFinitelyConstrained H`, `IsProperlyConstrained H` [Cle24, Definitions 5, 6].
* `dualParams Φ S`: the set `Λ_{Φ|S}` of the `l` with `⟪l, Φ x⟫ ≤ 1` for every `x ∈ S`
  [Cle24, §5, §8].
* `dualEClass Φ`: the dual e-class `{1 - ⟪l, Φ⟫ | l ∈ Λ_Φ}` [Cle24, Definition 7].
* `constraintSpan Φ`: the span `{⟪l, Φ⟫ | l ∈ V}` of the components of `Φ` [Cle24, §1.2].
* `IsCompatibleSet H S`, `IsMatchingSet H S`, `restrictHyp H S` [Cle24, Definitions 8, 9].
* `looseNull Φ Ψ`, `looseDualEClass Φ Ψ`: the loosely constrained hypothesis with tight constraint
  `Φ` and slack constraints `Ψ`, and its dual e-class [Cle24, Definition 10, Proposition 6].

## Implementation notes

The paper's sample space is a closed subset of `ℝⁿ`; the statements take a proper metric space
`𝓧`, which a closed subset of `ℝⁿ` is. The paper's constraints take values in `ℝᵐ`, with `λ · Φ` the
dot product; here they take values in a real inner product space `V`, and the components of `Φ`
are linearly independent when `l ↦ ⟪l, Φ⟫` is injective. The paper's e-variables take values in
`[0, ∞)`, which matters: with `∞` allowed, a point charged by no member of `H` could carry the value
`∞`, and [Cle24, Corollary 1] would fail. The restriction `H_S` of [Cle24, Definition 9] is a set of
measures on the subtype `S`.

## References

* [Cle24] E. Clerico, *Optimal e-value testing for properly constrained hypotheses*,
  arXiv:2412.21125v3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Clerico2024Optimal

section EClasses

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧}

/-- The **e-variables** of a hypothesis `H` in the sense of [Cle24, Definition 1]: the e-variables
for `H` that are finite everywhere. -/
def finiteEVars (H : Set (Measure 𝓧)) : Set (𝓧 → ℝ≥0∞) :=
  {E | IsEVar E H ∧ ∀ x, E x ≠ ∞}

/-- A **majorising e-class** [Cle24, Definition 3]: a set of e-variables such that every
e-variable is below one of them at every point, a complete class for the pointwise order. -/
def IsMajorisingEClass (H : Set (Measure 𝓧)) (𝒞 : Set (𝓧 → ℝ≥0∞)) : Prop :=
  Filter.IsCompleteClass ⊤ (finiteEVars H) 𝒞

/-- The **optimal e-class** [Cle24, Definition 3]: a majorising e-class contained in every
majorising e-class. -/
def IsOptimalEClass (H : Set (Measure 𝓧)) (𝒞 : Set (𝓧 → ℝ≥0∞)) : Prop :=
  IsMajorisingEClass H 𝒞 ∧ ∀ 𝒞', IsMajorisingEClass H 𝒞' → 𝒞 ⊆ 𝒞'

/-- A **maximal e-variable** [Cle24, Definition 4]: an e-variable with no e-variable strictly above
it at every point. -/
def IsMaximalEVar (H : Set (Measure 𝓧)) (E : 𝓧 → ℝ≥0∞) : Prop :=
  Maximal (· ∈ finiteEVars H) E

end EClasses

section Constraints

variable {𝓧 V : Type*} [TopologicalSpace 𝓧] {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- `Φ` is a **constraint** for the hypothesis `H` [Cle24, Definition 5]: `Φ` is continuous, `H` is
nonempty, and `H` is the set of the probability measures under which `Φ` is integrable with mean
`0`. -/
def IsConstraint (H : Set (Measure 𝓧)) (Φ : 𝓧 → V) : Prop :=
  Continuous Φ ∧ H.Nonempty ∧ H = meanNull Φ {0}

/-- A **proper constraint** [Cle24, Definition 5]: a constraint such that `0` is in the relative
interior of the convex hull of the values of `Φ`. -/
def IsProperConstraint (H : Set (Measure 𝓧)) (Φ : 𝓧 → V) : Prop :=
  IsConstraint H Φ ∧ (0 : V) ∈ intrinsicInterior ℝ (convexHull ℝ (range Φ))

/-- A **minimal constraint** [Cle24, Definition 5]: a constraint such that `0` is in the interior of
the convex hull of the values of `Φ`. -/
def IsMinimalConstraint (H : Set (Measure 𝓧)) (Φ : 𝓧 → V) : Prop :=
  IsConstraint H Φ ∧ (0 : V) ∈ interior (convexHull ℝ (range Φ))

/-- A **finitely constrained** hypothesis [Cle24, Definition 6]: it has a constraint with values in
some `ℝᵐ`. -/
def IsFinitelyConstrained (H : Set (Measure 𝓧)) : Prop :=
  ∃ (m : ℕ) (Φ : 𝓧 → EuclideanSpace ℝ (Fin m)), IsConstraint H Φ

/-- A **properly constrained** hypothesis [Cle24, Definition 6]: it has a proper constraint with
values in some `ℝᵐ`. -/
def IsProperlyConstrained (H : Set (Measure 𝓧)) : Prop :=
  ∃ (m : ℕ) (Φ : 𝓧 → EuclideanSpace ℝ (Fin m)), IsProperConstraint H Φ

/-- The set `Λ_{Φ|S}` of the `l` with `⟪l, Φ x⟫ ≤ 1` for every `x ∈ S` [Cle24, §8]; for `S = univ`
it is the set `Λ_Φ` of [Cle24, §5]. -/
def dualParams (Φ : 𝓧 → V) (S : Set 𝓧) : Set V :=
  {l | ∀ x ∈ S, ⟪l, Φ x⟫ ≤ 1}

/-- The **dual e-class** of `Φ` [Cle24, Definition 7]: the functions `1 - ⟪l, Φ⟫` with
`l ∈ Λ_Φ`. -/
noncomputable def dualEClass (Φ : 𝓧 → V) : Set (𝓧 → ℝ≥0∞) :=
  {E | ∃ l ∈ dualParams Φ univ, E = fun x ↦ ENNReal.ofReal (1 - ⟪l, Φ x⟫)}

/-- The **span** of the components of `Φ`, the functions `⟪l, Φ⟫` [Cle24, §1.2]. -/
def constraintSpan (Φ : 𝓧 → V) : Set (𝓧 → ℝ) :=
  range fun l : V ↦ fun x ↦ ⟪l, Φ x⟫

/-- A **compatible set** [Cle24, Definition 8]: a closed set that carries the support of a member
of `H`. -/
def IsCompatibleSet (H : Set (Measure 𝓧)) (S : Set 𝓧) : Prop :=
  IsClosed S ∧ ∃ P ∈ H, P.support ⊆ S

/-- A **matching set** [Cle24, Definition 8]: a closed set that is the support of a member of
`H`. -/
def IsMatchingSet (H : Set (Measure 𝓧)) (S : Set 𝓧) : Prop :=
  IsClosed S ∧ ∃ P ∈ H, P.support = S

/-- The **restriction** `H_S` of a hypothesis to a set `S` [Cle24, Definition 9], as a set of
measures on the subtype `S`: those whose image in `𝓧` is in `H`. -/
def restrictHyp (H : Set (Measure 𝓧)) (S : Set 𝓧) : Set (Measure S) :=
  {Q | Q.map (↑) ∈ H}

/-- The **loosely constrained hypothesis** with tight constraint `Φ` and slack constraints `Ψ i`
[Cle24, Definition 10]: the probability measures under which `Φ` and the `Ψ i` are integrable,
with `∫ Φ = 0` and `∫ Ψ i ≥ 0`. -/
def looseNull [MeasurableSpace 𝓧] {ι : Type*} (Φ : 𝓧 → V) (Ψ : ι → 𝓧 → ℝ) :
    Set (Measure 𝓧) :=
  {P | P ∈ meanNull Φ {0} ∧ ∀ i, Integrable (Ψ i) P ∧ 0 ≤ ∫ x, Ψ i x ∂P}

/-- The dual e-class of a loosely constrained hypothesis [Cle24, Proposition 6]: the functions
`1 - ⟪l, Φ⟫ - ∑ i, k i Ψ i` that are nonnegative, with `k ≥ 0`. -/
noncomputable def looseDualEClass {ι : Type*} [Fintype ι] (Φ : 𝓧 → V) (Ψ : ι → 𝓧 → ℝ) :
    Set (𝓧 → ℝ≥0∞) :=
  {E | ∃ (l : V) (k : ι → ℝ), (∀ i, 0 ≤ k i) ∧ (∀ x, ⟪l, Φ x⟫ + ∑ i, k i * Ψ i x ≤ 1) ∧
    E = fun x ↦ ENNReal.ofReal (1 - ⟪l, Φ x⟫ - ∑ i, k i * Ψ i x)}

end Constraints

end Clerico2024Optimal
