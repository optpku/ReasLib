/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.Algebra.Homology.Embedding.Functor
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Derived
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.ExtendScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushout base change for naive cotangent complexes

@stack 0FJU

For the canonical pushout `A' ⊗[A] B`, this file owns the chain-level comparison from the
termwise scalar extension of `NL{B⁄A}` to `NL{A' ⊗[A] B⁄A'}` and its derived counterpart.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape
open scoped DerivedTensorWithAlgebra NaiveCotangent TensorProduct

universe u

namespace Algebra.NaiveCotangent.Pushout

variable (A A' B : Type u)
variable [CommRing A] [CommRing A'] [CommRing B]
variable [Algebra A A'] [Algebra A B]

local notation "B'" => A' ⊗[A] B

-- Local instance justification (instance diamond): expose both canonical tensor-factor algebra
-- structures only in this pushout leaf, avoiding competing global instances.
attribute [local instance] Algebra.TensorProduct.leftAlgebra Algebra.TensorProduct.rightAlgebra

/-- The ordinary scalar extension of `NL{B⁄A}` to the canonical pushout ring. -/
@[stacks 0FJU "underived pushout base-change object"]
noncomputable abbrev underivedBaseChangeObject :
    DerivedCategory (ModuleCat B') :=
  DerivedCategory.Q.obj
    (((ModuleCat.extendScalars (algebraMap B B')).mapHomologicalComplex (up ℤ)).obj
      ((NL{B⁄A}).extend embeddingDownNat))

/- Proof strategy: compute both sides from the self-presentation of `B/A`.  Flatness of `B` over
`A` makes relation modules and Kähler differentials commute with the tensor-product pushout, so
`cochainMap` is a quasi-isomorphism; apply `DerivedCategory.Q.map_isIso`. -/

/- Proof strategy: factor `derivedComparison` as `DerivedBaseChange.selfComparison` followed by
`underivedComparison`.  The latter is an isomorphism by flatness; the Tor-amplitude bound upgrades
the truncated derived-to-underived comparison to an isomorphism on the full two-term object, so
the composite is an isomorphism. -/

end Algebra.NaiveCotangent.Pushout
