/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import ReasLib.AlgebraicTopology.SimplicialObject.PolynomialAugmentation
public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Polynomial simplicial resolutions

A resolution of `B` over `A` is a simplicial polynomial `A`-algebra augmentation whose
underlying simplicial-set map is a trivial Kan fibration.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.SimplicialObject
open Algebra
open AlgebraicTopology
open HomologicalComplex
open SSet.modelCategoryQuillen

universe u

namespace Algebra.PolynomialSite

variable {A : Type u} [CommRing A]

/-- The forgetful functor from commutative `A`-algebras to abelian groups. -/
def forgetToAddCommGrp : CommAlgCat.{u} A ⥤ AddCommGrpCat.{u} :=
  forget₂ (CommAlgCat.{u} A) CommRingCat.{u} ⋙
    forget₂ CommRingCat RingCat.{u} ⋙ forget₂ RingCat AddCommGrpCat.{u}

/-- The underlying simplicial abelian group of a simplicial commutative `A`-algebra. -/
def underlyingAddCommGrp (P : SimplicialObject (CommAlgCat.{u} A)) :
    SimplicialObject AddCommGrpCat.{u} :=
  P ⋙ forgetToAddCommGrp

variable {B : Type u} [CommRing B] [Algebra A B]
variable {P : SimplicialObject (CommAlgCat.{u} A)}
variable (ε : P ⟶ (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B))

/-- The underlying map of simplicial abelian groups of an algebra augmentation. -/
def underlyingAddCommGrpMap :
    underlyingAddCommGrp P ⟶
      underlyingAddCommGrp ((const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B)) :=
  Functor.whiskerRight ε forgetToAddCommGrp

/-- An augmentation of a simplicial `A`-algebra is a resolution of `B` over `A` when each
term is a polynomial `A`-algebra and the underlying simplicial-set map is a trivial Kan
fibration. -/
class IsResolution
    (ε : P ⟶ (const (CommAlgCat.{u} A)).obj (CommAlgCat.of A B)) : Prop where
  /-- Each term of the simplicial algebra is a polynomial `A`-algebra. -/
  isPolynomial : ∀ n, IsPolynomial A (P.obj n)
  /-- The underlying simplicial-set map is a trivial Kan fibration. -/
  trivialKan : I.rlp (underlyingSSetMap ε)

namespace IsResolution

end IsResolution

end Algebra.PolynomialSite
