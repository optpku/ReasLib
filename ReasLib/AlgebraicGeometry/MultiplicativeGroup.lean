/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec

/-!
# The multiplicative group scheme

This module constructs the integral multiplicative group scheme from the Laurent-polynomial
Hopf algebra, its canonical base changes, and its units-valued functor of points.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.MultiplicativeGroup

/-- The multiplicative group scheme over `Spec (ULift ℤ)`, with coordinate ring
`LaurentPolynomial (ULift ℤ)`. -/
def overInt : Over (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
  Over.mk (Spec.map (CommRingCat.ofHom LaurentPolynomial.C))

/-- The underlying scheme map of the unit of the integral multiplicative group. -/
def oneLeft :
    (𝟙_ (Over (Spec (CommRingCat.of (ULift.{u} ℤ))))).left ⟶ overInt.left :=
  Spec.map (CommRingCat.ofHom
    (Bialgebra.counitAlgHom (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ))).toRingHom)

/-- The underlying scheme map of multiplication, induced by Laurent comultiplication. -/
def mulLeft : (overInt ⊗ overInt).left ⟶ overInt.left :=
  (pullbackSpecIso (ULift.{u} ℤ)
      (LaurentPolynomial (ULift.{u} ℤ)) (LaurentPolynomial (ULift.{u} ℤ))).hom ≫
    Spec.map (CommRingCat.ofHom
      (Bialgebra.comulAlgHom (ULift.{u} ℤ) (LaurentPolynomial (ULift.{u} ℤ))).toRingHom)

/-- The underlying scheme map of inversion, induced by `T n ↦ T (-n)`. -/
def invLeft : overInt.left ⟶ overInt.left :=
  Spec.map (CommRingCat.ofHom
    ((LaurentPolynomial.invert :
        LaurentPolynomial (ULift.{u} ℤ) ≃ₐ[ULift.{u} ℤ]
          LaurentPolynomial (ULift.{u} ℤ)).toAlgHom.toRingHom))

/-- A unit determines the Laurent-polynomial evaluation homomorphism over `ULift ℤ`. -/
def ringHomOfUnit (A : CommRingCat.{u}) (x : Aˣ) :
    CommRingCat.of (LaurentPolynomial (ULift.{u} ℤ)) ⟶ A :=
  CommRingCat.ofHom (LaurentPolynomial.eval₂
    ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) x)

/-- The contravariant functor of units in global sections. -/
def unitsFunctor : Scheme.{u}ᵒᵖ ⥤ CommGrpCat.{u} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

/-- The relative functor of units over `S`. -/
def relativeUnitsFunctor (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ CommGrpCat.{u} :=
  (Over.forget S).op ⋙ unitsFunctor

/-- The group-valued functor of points of the multiplicative group scheme over `S`. -/
def points (S : Scheme.{u}) : (Over S)ᵒᵖ ⥤ GrpCat.{u} :=
  relativeUnitsFunctor S ⋙ forget₂ CommGrpCat GrpCat

/-- Morphisms over `Spec (ULift ℤ)` into `overInt` are equivalent to morphisms of their
underlying schemes. -/
def homOverEquivLeftOverInt (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ)))) :
    (T ⟶ overInt) ≃ (T.left ⟶ overInt.left) where
  toFun f := f.left
  invFun f :=
    Over.homMk f (by
      exact specULiftZIsTerminal.hom_ext (f ≫ overInt.hom) T.hom)
  left_inv := by
    intro f
    cases f
    rfl
  right_inv := by
    intro f
    rfl

end AlgebraicGeometry.MultiplicativeGroup
