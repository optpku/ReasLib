/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Weil
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ClosedPoint
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Effective
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.FunctionField
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.CanonicalDivisor

/-!
# Polynomial linear systems on plane quintics

Polynomial sections on the standard affine chart describe residual canonical
forms and the associated Riemann–Roch spaces of five-point divisors.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpace.PlaneCurve
open MvPolynomial
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- The image of a bivariate polynomial in the affine function field `K`. -/
def polynomialFrac {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k)
    [IsDomain (affineCoordinateRing F)] (h : MvPolynomial (Fin 2) k) :
    fractionField F :=
  algebraMap (affineCoordinateRing F) (fractionField F)
    (Ideal.Quotient.mk (Ideal.span {affineEquation F}) h)

/-- `polynomialFrac F h` is the class of `h` in `K = Frac(k[x, y] / (f))`. -/
theorem polynomialFrac_eq {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k)
    [IsDomain (affineCoordinateRing F)] (h : MvPolynomial (Fin 2) k) :
    polynomialFrac F h =
      algebraMap (affineCoordinateRing F) (fractionField F)
        (Ideal.Quotient.mk (Ideal.span {affineEquation F}) h) := rfl

/-- The section of a bivariate polynomial on the standard affine chart of `C`. -/
def affinePolynomialSection {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 5)
    [Curve (planeCurveOver 5 F hF)] (h : MvPolynomial (Fin 2) k) :
    Γ((abstractCurve 5 F hF).left, standardChartOpen 5 F hF) :=
  MvPolynomial.eval₂
    (Scheme.Hom.sectionsMap (abstractCurve 5 F hF).hom (standardChartOpen 5 F hF))
    (standardChartSection 5 F hF) h

/-- `affinePolynomialSection` is evaluation of `h` on the pulled-back chart coordinates. -/
theorem affinePolynomialSection_eq {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 5)
    [Curve (planeCurveOver 5 F hF)] (h : MvPolynomial (Fin 2) k) :
    affinePolynomialSection F hF h =
      MvPolynomial.eval₂
        (Scheme.Hom.sectionsMap (abstractCurve 5 F hF).hom (standardChartOpen 5 F hF))
        (standardChartSection 5 F hF) h := rfl

/-- A polynomial vanishes at an affine chart point when the residue of its section is zero. -/
def VanishesAt {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 5)
    [Curve (planeCurveOver 5 F hF)] {x : (abstractCurve 5 F hF).left}
    (hx : x ∈ standardChartOpen 5 F hF) (h : MvPolynomial (Fin 2) k) : Prop :=
  (abstractCurve 5 F hF).left.residue x
      ((abstractCurve 5 F hF).left.presheaf.germ (standardChartOpen 5 F hF) x hx
        (affinePolynomialSection F hF h)) = 0

/-- Unfold `VanishesAt` as vanishing of the residue of the affine polynomial section. -/
theorem vanishesAt_iff {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 5)
    [Curve (planeCurveOver 5 F hF)] {x : (abstractCurve 5 F hF).left}
    (hx : x ∈ standardChartOpen 5 F hF) (h : MvPolynomial (Fin 2) k) :
    VanishesAt F hF hx h ↔
      (abstractCurve 5 F hF).left.residue x
          ((abstractCurve 5 F hF).left.presheaf.germ (standardChartOpen 5 F hF) x hx
            (affinePolynomialSection F hF h)) = 0 := Iff.rfl

/-- Residual canonical forms `h • ω` of total degree at most `2` through five affine points. -/
def residualCanonicalSpace {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 5)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver 5 F hF)]
    (P : Fin 5 → (abstractCurve 5 F hF).left)
    (h_affine : ∀ i, P i ∈ standardChartOpen 5 F hF) :
    Set (Ω[fractionField F⁄k]) :=
  {ω | ∃ h : MvPolynomial (Fin 2) k,
    h.totalDegree ≤ 2 ∧ (∀ i, VanishesAt F hF (h_affine i) h) ∧
      ω = polynomialFrac F h • canonicalForm F}

/-- Membership in the residual canonical space is a degree-`≤ 2` vanishing polynomial
multiple of `canonicalForm F`. -/
theorem mem_residualCanonicalSpace {k : Type u} [Field k]
    (F : MvPolynomial (Fin 3) k) (hF : F ∈ ProjectiveSpace.grading k 2 5)
    [IsDomain (affineCoordinateRing F)] [Curve (planeCurveOver 5 F hF)]
    (P : Fin 5 → (abstractCurve 5 F hF).left)
    (h_affine : ∀ i, P i ∈ standardChartOpen 5 F hF)
    (ω : Ω[fractionField F⁄k]) :
    ω ∈ residualCanonicalSpace F hF P h_affine ↔
      ∃ h : MvPolynomial (Fin 2) k,
        h.totalDegree ≤ 2 ∧ (∀ i, VanishesAt F hF (h_affine i) h) ∧
          ω = polynomialFrac F h • canonicalForm F := Iff.rfl

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
