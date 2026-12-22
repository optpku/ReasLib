/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.RingTheory.GradedAlgebra.Quotient
public import ReasLib.AlgebraicGeometry.Scheme.SpecInt
public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.AlgebraicGeometry.EllipticCurve.Family

/-!
# The Weierstrass scheme

The affine scheme W = Spec of the localized Weierstrass ring, carrying the universal cubic,
its projection, and the infinity section (0 : 1 : 0).
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousIdeal HomogeneousLocalization
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.WeierstrassScheme

/-- The five Weierstrass coefficient indices a1, a2, a3, a4, a6. -/
inductive Coeff : Type
  /-- The coefficient a1. -/
  | a1
  /-- The coefficient a2. -/
  | a2
  /-- The coefficient a3. -/
  | a3
  /-- The coefficient a4. -/
  | a4
  /-- The coefficient a6. -/
  | a6
  deriving DecidableEq

/-- The polynomial ring ℤ[a1, a2, a3, a4, a6] in universe u. -/
abbrev coeffRing : Type u :=
  MvPolynomial (ULift.{u} Coeff) (ULift.{u} ℤ)

/-- The universal Weierstrass curve over ℤ[a1, a2, a3, a4, a6]. -/
@[expose]
def universal : WeierstrassCurve coeffRing where
  a₁ := MvPolynomial.X ⟨.a1⟩
  a₂ := MvPolynomial.X ⟨.a2⟩
  a₃ := MvPolynomial.X ⟨.a3⟩
  a₄ := MvPolynomial.X ⟨.a4⟩
  a₆ := MvPolynomial.X ⟨.a6⟩

/-- The discriminant Δ of the universal Weierstrass curve. -/
@[expose]
def Δ : coeffRing :=
  universal.Δ

/-- The coordinate ring of the Weierstrass scheme, obtained by inverting Δ. -/
abbrev ring : Type u :=
  Localization.Away Δ

/-- The Weierstrass curve with coefficients in the localized ring. -/
@[expose]
def curve : WeierstrassCurve ring :=
  universal.map (algebraMap coeffRing ring)

/-- The homogeneous Weierstrass cubic on P2 over the localized ring. -/
@[expose]
def projectivePolynomial : MvPolynomial (Fin 3) ring :=
  WeierstrassCurve.Projective.polynomial curve

/-- The homogeneous ideal of the universal Weierstrass cubic. -/
@[expose]
def projectiveIdeal : HomogeneousIdeal (ProjectiveSpace.grading ring 2) :=
  Ideal.homogeneousHull _ (Ideal.span {projectivePolynomial})

/-- The canonical graded-algebra structure on the homogeneous quotient by the Weierstrass cubic. -/
instance projectiveQuotientGradedAlgebra :
    GradedAlgebra
      (GradedAlgebra.Quotient.grading (ProjectiveSpace.grading ring 2)
        projectiveIdeal.toIdeal) :=
  GradedAlgebra.Quotient.gradedAlgebra _ _ projectiveIdeal.isHomogeneous

/-- The internal grading on the homogeneous quotient by the Weierstrass cubic. -/
abbrev familyGrading : ℕ → Submodule ring (MvPolynomial (Fin 3) ring ⧸ projectiveIdeal.toIdeal) :=
  GradedAlgebra.Quotient.grading (ProjectiveSpace.grading ring 2) projectiveIdeal.toIdeal

/-- The Weierstrass scheme W as Spec of the localized coefficient ring. -/
@[expose]
def scheme : Scheme.{u} :=
  Spec (.of ring)

/-- The structure morphism W to Spec ℤ. -/
@[expose]
def toSpecInt : scheme ⟶ Scheme.specULiftZ :=
  Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) ring))

/-- The Weierstrass scheme as an object of the slice over Spec ℤ. -/
@[expose]
def overInt : Over Scheme.specULiftZ :=
  Over.mk toSpecInt

/-- The total space E_W of the universal Weierstrass family, realized as the projective spectrum
of the homogeneous quotient by the Weierstrass cubic. -/
@[expose]
def familyTotal : Scheme.{u} :=
  Proj familyGrading

-- Canonical instance search for the localized quotient exceeds the default budget.

-- Canonical instance search for the localized quotient exceeds the default budget.

-- Canonical instance search for the localized quotient exceeds the default budget.

/-- The homogeneous coordinate Y on the Weierstrass quotient, as a degree-one element. -/
private def familyYHomogeneous : familyGrading 1 :=
  GradedAlgebra.Quotient.componentMap (ProjectiveSpace.grading ring 2) projectiveIdeal.toIdeal 1
    ⟨MvPolynomial.X (1 : Fin 3),
      (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X (1 : Fin 3))).mpr
        (MvPolynomial.isHomogeneous_X ring (1 : Fin 3))⟩

/-- The image of the homogeneous coordinate Y in the Weierstrass quotient ring. -/
private def familyY : MvPolynomial (Fin 3) ring ⧸ projectiveIdeal.toIdeal :=
  familyYHomogeneous

/-- Evaluation of homogeneous coordinates at the infinity point (0 : 1 : 0). -/
private def originEval : MvPolynomial (Fin 3) ring →+* ring :=
  MvPolynomial.eval fun i ↦ if i = (1 : Fin 3) then 1 else 0

-- Canonical instance search for the localized quotient exceeds the default budget.

-- Canonical instance search for the localized quotient exceeds the default budget.

-- Canonical instance search for the localized quotient exceeds the default budget.

end AlgebraicGeometry.WeierstrassScheme
