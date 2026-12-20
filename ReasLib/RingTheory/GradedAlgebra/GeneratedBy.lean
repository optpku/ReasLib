/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generation by a homogeneous graded piece

This leaf owns generation of an internally graded commutative semiring over its degree-zero
piece by an arbitrary chosen homogeneous component.  It is independent of a direct-sum
decomposition, localization, and any degree-one specialization.
-/

@[expose] public section

universe u v

namespace GradedAlgebra

variable {ι : Type u} [AddMonoid ι]
variable {S : Type v} {σ : Type*}
variable [CommSemiring S] [SetLike σ S] [AddSubmonoidClass σ S]

/-- The ambient semiring is generated over the degree-zero piece by one chosen homogeneous piece.

The degree `d` is an explicit mathematical input: degree-one generation is the specialization
`GeneratedBy 𝒜 1`, rather than a separate foundational notion. -/
@[stacks 052N "generation by one graded piece"]
def GeneratedBy (𝒜 : ι → σ) [SetLike.GradedMonoid 𝒜] (d : ι) : Prop :=
  Algebra.adjoin (𝒜 0) (𝒜 d : Set S) = ⊤

end GradedAlgebra
