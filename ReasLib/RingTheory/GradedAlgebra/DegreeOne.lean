/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Noetherian
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-one generation of internally graded semirings

This leaf specializes the neutral `GradedAlgebra.GeneratedBy` API to degree one and records the
Noetherian finite-witness result that specifically concerns nonnegatively degree-one-generated
algebras.
-/

@[expose] public section

universe u v

namespace GradedAlgebra

variable {ι : Type u} [AddMonoid ι]
variable {S : Type v} {σ : Type*}
variable [CommSemiring S] [SetLike σ S] [AddSubmonoidClass σ S]

/-- A multiplicatively graded family of additive subobjects generates its ambient commutative
semiring over the degree-zero component from the degree-one component.  Only the graded-monoid
structure is needed here; a direct-sum decomposition is not part of this predicate. -/
@[stacks 052N "degree-one generation"]
abbrev DegreeOneGenerated (𝒜 : ι → σ) [One ι] [SetLike.GradedMonoid 𝒜] : Prop :=
  GeneratedBy 𝒜 1

end GradedAlgebra
