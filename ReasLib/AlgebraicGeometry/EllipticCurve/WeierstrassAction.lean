/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import ReasLib.AlgebraicGeometry.EllipticCurve.WeierstrassFamily
public import ReasLib.AlgebraicGeometry.GeneralLinear.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.OverSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action

/-!
# Admissible changes of Weierstrass variables

The smooth affine group scheme `H = Spec(ℤ[u, u⁻¹, r, s, t])` represents admissible
changes of variables. Its faithful matrix realization and its action on the canonical
Weierstrass scheme `W = Spec(ℤ[a₁, a₂, a₃, a₄, a₆, 1/Δ])` are constructed explicitly.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits Opposite
open CartesianMonoidalCategory MonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj MonoidalLeftAction

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

/-- The unique morphism from a scheme over `Spec ℤ` to the identity object. -/
private def toTerminal (T : Over EllipticCurve.Moduli.specInt) : T ⟶ Over.mk (𝟙 EllipticCurve.Moduli.specInt) :=
  Over.homMk T.hom (Category.comp_id T.hom)

/-- The underlying scheme map of `toTerminal T` is the structure morphism of `T`. -/
private theorem toTerminal_left (T : Over EllipticCurve.Moduli.specInt) : (toTerminal T).left = T.hom :=
  rfl

/-- The terminal algebraic space `Spec ℤ` over itself. -/
def terminalSpace : AlgebraicSpace EllipticCurve.Moduli.specInt :=
  AlgebraicSpace.ofOver (Over.mk (𝟙 EllipticCurve.Moduli.specInt))

/-- `terminalSpace` is `ofOver` of the identity over `Spec ℤ`. -/
theorem terminalSpace_eq : terminalSpace = AlgebraicSpace.ofOver (Over.mk (𝟙 EllipticCurve.Moduli.specInt)) :=
  rfl

/-- The Weierstrass scheme as an algebraic space over the terminal algebraic space. -/
def schemeAsOver : Over terminalSpace :=
  Over.mk (AlgebraicSpace.ofOverMap
    (Over.homMk WeierstrassScheme.overInt.hom
      (Category.comp_id WeierstrassScheme.overInt.hom)))

/-- The underlying algebraic space of `schemeAsOver` is `ofOver` of the Weierstrass scheme. -/
theorem schemeAsOver_left : schemeAsOver.left = AlgebraicSpace.ofOver WeierstrassScheme.overInt :=
  rfl

/-- Parameters `(u, r, s, t)` of an admissible change of variables. -/
inductive GroupParam : Type
  /-- The unit coefficient `u`. -/
  | u
  /-- The translation coefficient `r`. -/
  | r
  /-- The shear coefficient `s`. -/
  | s
  /-- The translation coefficient `t`. -/
  | t
  deriving DecidableEq

/-- The polynomial ring `ℤ[u, r, s, t]` in universe `u`. -/
abbrev groupPolynomial : Type u :=
  MvPolynomial (ULift.{u} GroupParam) (ULift.{u} ℤ)

/-- The coordinate function `u`. -/
def groupUnit : groupPolynomial :=
  MvPolynomial.X ⟨.u⟩

/-- `groupUnit` is the variable `u`. -/
theorem groupUnit_eq : groupUnit = MvPolynomial.X ⟨.u⟩ :=
  rfl

/-- The coordinate ring of `H`, obtained by inverting `u`. -/
abbrev groupRing : Type u :=
  Localization.Away groupUnit

/-- The structure morphism of `H` on coordinate rings. -/
def groupToBase : CommRingCat.of (ULift.{u} ℤ) ⟶ CommRingCat.of groupRing :=
  CommRingCat.ofHom ((algebraMap groupPolynomial groupRing).comp MvPolynomial.C)

/-- The group scheme `H` of admissible changes of variables, as an object over `Spec ℤ`. -/
def groupScheme : Over EllipticCurve.Moduli.specInt :=
  OverSpec.affine groupToBase

/-- The underlying scheme of `groupScheme` is `Spec(ℤ[u, u⁻¹, r, s, t])`. -/
theorem groupScheme_left : groupScheme.left = Spec (CommRingCat.of groupRing) :=
  rfl

/-- Polynomial evaluation of `(u, r, s, t)` at an admissible change of variables. -/
def polynomialEval {A : Type u} [CommRing A] (φ : ULift.{u} ℤ →+* A)
    (C : WeierstrassCurve.VariableChange A) : groupPolynomial →+* A :=
  MvPolynomial.eval₂Hom φ fun i ↦
    match i.down with
    | .u => (C.u : A)
    | .r => C.r
    | .s => C.s
    | .t => C.t

/-- The unit `u` recovered from a coordinate-ring homomorphism out of `groupRing`. -/
def unitOfHom {A : Type u} [CommRing A] (ψ : groupRing →+* A) : Aˣ :=
  ((IsLocalization.Away.algebraMap_isUnit groupUnit).map ψ).unit

/-- The admissible change of variables classified by a coordinate-ring homomorphism. -/
def variableChangeOfHom {A : Type u} [CommRing A] (ψ : groupRing →+* A) :
    WeierstrassCurve.VariableChange A where
  u := unitOfHom ψ
  r := ψ (algebraMap groupPolynomial groupRing (MvPolynomial.X ⟨.r⟩))
  s := ψ (algebraMap groupPolynomial groupRing (MvPolynomial.X ⟨.s⟩))
  t := ψ (algebraMap groupPolynomial groupRing (MvPolynomial.X ⟨.t⟩))

/-- The admissible change of variables recovered from a compatible coordinate-ring homomorphism. -/
def variableChangeOfCompatible {T : Over EllipticCurve.Moduli.specInt} (ψ : OverSpec.CompatibleRingHom groupToBase T) :
    WeierstrassCurve.VariableChange Γ(T.left, ⊤) :=
  variableChangeOfHom ψ.right.hom

/-- The group of admissible changes of variables over the global sections of an object over
`Spec ℤ`. -/
def variableChangeFunctorObj (T : (Over EllipticCurve.Moduli.specInt)ᵒᵖ) : GrpCat.{u} :=
  GrpCat.of (WeierstrassCurve.VariableChange Γ((unop T).left, ⊤))

/-- The point-group map induced by pullback of global sections. -/
def variableChangeFunctorMap {T T' : (Over EllipticCurve.Moduli.specInt)ᵒᵖ} (f : T ⟶ T') :
    variableChangeFunctorObj T ⟶ variableChangeFunctorObj T' :=
  GrpCat.ofHom (WeierstrassCurve.VariableChange.mapHom (Scheme.Hom.appTop f.unop.left).hom)

/-- The row-coordinate matrix of an admissible change of variables `(u, r, s, t)`.
The shear entry is `u²s`: the unrestricted matrix shear coordinate equals `u²` times
mathlib's parameter `s`. Since `u` is a unit, this is an invertible reparameterization. -/
def toGLMatrixVal {A : Type u} [CommRing A] (C : WeierstrassCurve.VariableChange A) :
    Matrix (ULift.{u} (Fin 3)) (ULift.{u} (Fin 3)) A :=
  fun i j ↦
    match i.down.val, j.down.val with
    | 0, 0 => (C.u : A) ^ 2
    | 0, 1 => (C.u : A) ^ 2 * C.s
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => (C.u : A) ^ 3
    | 1, 2 => 0
    | 2, 0 => C.r
    | 2, 1 => C.t
    | 2, 2 => 1
    | _, _ => 0

/-- Evaluation of Weierstrass coefficients at a Weierstrass curve. -/
def weierstrassEval {A : Type u} [CommRing A] (φ : ULift.{u} ℤ →+* A)
    (W : WeierstrassCurve A) : WeierstrassScheme.coeffRing →+* A :=
  MvPolynomial.eval₂Hom φ fun i ↦
    match i.down with
    | .a1 => W.a₁
    | .a2 => W.a₂
    | .a3 => W.a₃
    | .a4 => W.a₄
    | .a6 => W.a₆

/-- The coordinate-ring map classified by a morphism into `W`. -/
def ringHomOfScheme {T : Over EllipticCurve.Moduli.specInt} (f : T ⟶ WeierstrassScheme.overInt) :
    WeierstrassScheme.ring →+* Γ(T.left, ⊤) :=
  (homToSpecGlobalSectionsEquiv T.left (CommRingCat.of WeierstrassScheme.ring) f.left).hom

/-- The Weierstrass curve classified by a morphism into `W`. -/
def curveOfHom {T : Over EllipticCurve.Moduli.specInt} (f : T ⟶ WeierstrassScheme.overInt) : WeierstrassCurve Γ(T.left, ⊤) where
  a₁ := ringHomOfScheme f
      (algebraMap WeierstrassScheme.coeffRing WeierstrassScheme.ring (MvPolynomial.X ⟨.a1⟩))
  a₂ := ringHomOfScheme f
      (algebraMap WeierstrassScheme.coeffRing WeierstrassScheme.ring (MvPolynomial.X ⟨.a2⟩))
  a₃ := ringHomOfScheme f
      (algebraMap WeierstrassScheme.coeffRing WeierstrassScheme.ring (MvPolynomial.X ⟨.a3⟩))
  a₄ := ringHomOfScheme f
      (algebraMap WeierstrassScheme.coeffRing WeierstrassScheme.ring (MvPolynomial.X ⟨.a4⟩))
  a₆ := ringHomOfScheme f
      (algebraMap WeierstrassScheme.coeffRing WeierstrassScheme.ring (MvPolynomial.X ⟨.a6⟩))

/-- The algebraic space underlying `H`. -/
def groupOfScheme : AlgebraicSpace EllipticCurve.Moduli.specInt :=
  AlgebraicSpace.ofOver groupScheme

/-- `groupOfScheme` is `ofOver` of `groupScheme`. -/
theorem groupOfScheme_eq : groupOfScheme = AlgebraicSpace.ofOver groupScheme :=
  rfl

end AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient
