/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Basic.Finite.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.Scheme.Automorphism.UniversalFamily
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.AdmissibleSpan
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.StructureSheaf
public import ReasLib.CategoryTheory.Limits.Shapes.Equalizer

/-!
# A non-reduced automorphism group of a fat-point pushout

This file records the glued curve obtained by identifying two copies of the projective line along
three double points, together with the dual-number automorphism that shows `Aut` is non-reduced.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Polynomial
open scoped AlgebraicGeometry DualNumber

noncomputable section

universe u

namespace AlgebraicGeometry.FatPointPushout

variable {k : Type u} [Field k]

/-- The square of the maximal ideal at a `k`-point `a` of the affine line. -/
def doublePointIdeal (a : k) : Ideal (Polynomial k) :=
  Ideal.span ({X - C a} : Set (Polynomial k)) ^ 2

/-- The fat point `Spec(k[t] / (t - a)^2)`. -/
abbrev doublePoint (a : k) : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k ⧸ doublePointIdeal a))

/-- The coordinate ring of one fat point. -/
abbrev doublePointRing (a : k) : Type u :=
  Polynomial k ⧸ doublePointIdeal a

/-- The closed thickening `T` is the coproduct of the three fat points. -/
def thickening (a b c : k) : Scheme.{u} :=
  doublePoint a ⨿ (doublePoint b ⨿ doublePoint c)

/-- The standard identification of the projective-line affine chart with `Spec(k[t])`. -/
def affineLineIso :
    Scheme.affineSpaceOfRing 1 k ≅ Spec (CommRingCat.of (Polynomial k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k) ≪≫
    Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso
        (MvPolynomial.uniqueAlgEquiv k (ULift.{u} (Fin 1))).toRingEquiv).op.symm

/-- The open immersion `A^1_k ⊂ P^1_k` realized on `Spec(k[t])`. -/
def affineLineι : Spec (CommRingCat.of (Polynomial k)) ⟶ ProjectiveLine.scheme k :=
  affineLineIso.inv ≫ (ProjectiveLine.chartXIso k).inv ≫ (ProjectiveLine.chartX k).ι

/-- The canonical closed immersion of one fat point into the affine line. -/
def doublePointToAffineLine (a : k) :
    doublePoint a ⟶ Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (doublePointIdeal a)))

/-- The closed immersion of one fat point into `P^1_k` along `A^1_k`. -/
def doublePointToProjectiveLine (a : k) :
    doublePoint a ⟶ ProjectiveLine.scheme k :=
  doublePointToAffineLine a ≫ affineLineι

/-- The closed immersion `T ⟶ P^1_k` of the three fat points. -/
def closedImmersion (a b c : k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : thickening a b c ⟶ ProjectiveLine.scheme k :=
  coprod.desc (doublePointToProjectiveLine a)
    (coprod.desc (doublePointToProjectiveLine b) (doublePointToProjectiveLine c))

/-- The coproduct of two affine lines, used as the source of the affine open `U`. -/
def affineCoprod (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k)) ⨿ Spec (CommRingCat.of (Polynomial k))

/-- The left parallel arrow of the equalizer, reducing the first factor at `a, b, c`. -/
def equalizerLeft (a b c : k) :
    Polynomial k × Polynomial k →+* doublePointRing a × doublePointRing b × doublePointRing c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdeal a)).comp (RingHom.fst (Polynomial k) (Polynomial k)))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdeal b)).comp (RingHom.fst (Polynomial k) (Polynomial k)))
      ((Ideal.Quotient.mk (doublePointIdeal c)).comp (RingHom.fst (Polynomial k) (Polynomial k))))

/-- The right parallel arrow of the equalizer, reducing the second factor at `a, b, c`. -/
def equalizerRight (a b c : k) :
    Polynomial k × Polynomial k →+* doublePointRing a × doublePointRing b × doublePointRing c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdeal a)).comp (RingHom.snd (Polynomial k) (Polynomial k)))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdeal b)).comp (RingHom.snd (Polynomial k) (Polynomial k)))
      ((Ideal.Quotient.mk (doublePointIdeal c)).comp (RingHom.snd (Polynomial k) (Polynomial k))))

/-- The square of the principal ideal generated by `X - C (algebraMap k (DualNumber k) a)` in `Polynomial (DualNumber k)`. -/
def doublePointIdealDualNumber (a : k) : Ideal (Polynomial (DualNumber k)) :=
  Ideal.span ({X - C (algebraMap k (DualNumber k) a)} : Set (Polynomial (DualNumber k))) ^ 2

/-- The dual-number coordinate ring of one fat point. -/
abbrev doublePointRingDualNumber (a : k) : Type u :=
  Polynomial (DualNumber k) ⧸ doublePointIdealDualNumber a

/-- The left equalizer leg after base change to the dual numbers. -/
def equalizerLeftDualNumber (a b c : k) :
    Polynomial (DualNumber k) × Polynomial (DualNumber k) →+*
      doublePointRingDualNumber a × doublePointRingDualNumber b × doublePointRingDualNumber c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
      (RingHom.fst (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdealDualNumber b)).comp
        (RingHom.fst (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
      ((Ideal.Quotient.mk (doublePointIdealDualNumber c)).comp
        (RingHom.fst (Polynomial (DualNumber k)) (Polynomial (DualNumber k)))))

/-- The right equalizer leg after base change to the dual numbers. -/
def equalizerRightDualNumber (a b c : k) :
    Polynomial (DualNumber k) × Polynomial (DualNumber k) →+*
      doublePointRingDualNumber a × doublePointRingDualNumber b × doublePointRingDualNumber c :=
  RingHom.prod
    ((Ideal.Quotient.mk (doublePointIdealDualNumber a)).comp
      (RingHom.snd (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
    (RingHom.prod
      ((Ideal.Quotient.mk (doublePointIdealDualNumber b)).comp
        (RingHom.snd (Polynomial (DualNumber k)) (Polynomial (DualNumber k))))
      ((Ideal.Quotient.mk (doublePointIdealDualNumber c)).comp
        (RingHom.snd (Polynomial (DualNumber k)) (Polynomial (DualNumber k)))))

/-- The product of translations on the two affine charts. -/
def translationProd :
    Polynomial (DualNumber k) × Polynomial (DualNumber k) →ₐ[DualNumber k]
      Polynomial (DualNumber k) × Polynomial (DualNumber k) :=
  AlgHom.prodMap
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom

/-- The equalizer of the dual-number parallel pair `A[t] × A[t] ⇉ ∏ A[t]/(t - p)^2`. -/
def equalizerDualNumber (a b c : k) :
    Subring (Polynomial (DualNumber k) × Polynomial (DualNumber k)) :=
  (equalizerLeftDualNumber a b c).eqLocus (equalizerRightDualNumber a b c)

/-- Base change of the affine line from `k` to `DualNumber k`. -/
def polynomialBaseChange :
    Spec (CommRingCat.of (Polynomial (DualNumber k))) ⟶
      Spec (CommRingCat.of (Polynomial k)) :=
  Spec.map (CommRingCat.ofHom (mapRingHom (algebraMap k (DualNumber k))))

/-- The scheme morphism `Spec(A[t]) ⟶ Spec(A[t])` associated to translation `t ↦ t + ε`. -/
def translationSpec :
    Spec (CommRingCat.of (Polynomial (DualNumber k))) ⟶
      Spec (CommRingCat.of (Polynomial (DualNumber k))) :=
  Spec.map (CommRingCat.ofHom
    (Polynomial.algEquivAevalXAddC (ε : DualNumber k)).toAlgHom.toRingHom)

end AlgebraicGeometry.FatPointPushout
