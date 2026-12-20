/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Retract
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.AlgHom.ULift

@[expose] public section

/-!
# Retract extensions of commutative algebras

A retract extension bundles the intermediate algebra and its retraction.
The categorical bridge uses universe lifts only at the `CommRingCat`
boundary; map-facing consumers work with the original rings.
-/

open CategoryTheory

universe u v w

namespace Algebra

/-- An `A`-algebra over `R` equipped with an `A`-algebra retraction back to
`A`. -/
@[stacks 07CE "retract extension of an algebra"]
structure RetractExtension (R : Type u) (A : Type v)
    [CommRing R] [CommRing A] [Algebra R A] where
  /-- The carrier of the retract extension. -/
  carrier : Type w
  /-- The carrier is a commutative ring. -/
  [instCommRing : CommRing carrier]
  /-- The carrier is an algebra over the base ring. -/
  [instAlgebraBase : Algebra R carrier]
  /-- The carrier is an algebra over the source algebra. -/
  [instAlgebraSource : Algebra A carrier]
  /-- The two algebra structures form the expected scalar tower. -/
  [instScalarTower : IsScalarTower R A carrier]
  /-- The retraction to the source algebra. -/
  retraction : carrier →ₐ[A] A

attribute [instance] RetractExtension.instCommRing
  RetractExtension.instAlgebraBase RetractExtension.instAlgebraSource
  RetractExtension.instScalarTower

namespace RetractExtension

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

/-- Build a retract extension from an algebra retraction.  The carrier and its
algebra structures are inferred from the retraction and the ambient instances. -/
@[stacks 07CE "retract extension constructor"]
def of {B : Type w} [CommRing B] [Algebra R B] [Algebra A B]
    [IsScalarTower R A B] (retraction : B →ₐ[A] A) :
    RetractExtension.{u, v, w} R A where
  carrier := B
  instCommRing := inferInstance
  instAlgebraBase := inferInstance
  instAlgebraSource := inferInstance
  instScalarTower := inferInstance
  retraction := retraction

end RetractExtension

end Algebra
