/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Closed subschemes of projective space

Closed subschemes of standard projective space determine homogeneous coordinate ideals by
restricting homogeneous polynomials, viewed as sections of twists, to the closed subscheme.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme

section

variable {R : Type u} [CommRing R]

/-- The restriction map from degree-`d` homogeneous polynomials to global sections of the
chosen degree-`d` twist pulled back to a closed subscheme of standard projective space. -/
abbrev degreeMap
    (n : ℕ) (Z : (ProjectiveSpace.scheme R n).IdealSheafData)
    (P : ProjTwistPresentation (ProjectiveSpace.grading R n))
    (d : ℕ) :
    AddCommGrpCat.of (ProjectiveSpace.grading R n d) ⟶
      Scheme.Modules.globalSections
        ((Scheme.Modules.pullback Z.subschemeι).obj (P.actualTwist d)) :=
  P.actualSectionMap d ≫
    Scheme.Modules.globalSectionsPullback Z.subschemeι (P.actualTwist d)

/-- A polynomial vanishes on a closed subscheme with respect to a chosen twist presentation
when each homogeneous component restricts to zero. -/
def Vanishes
    (n : ℕ) (Z : (ProjectiveSpace.scheme R n).IdealSheafData)
    (P : ProjTwistPresentation (ProjectiveSpace.grading R n))
    (f : MvPolynomial (Fin (n + 1)) R) : Prop :=
  ∀ d : ℕ,
    degreeMap n Z P d
      (DirectSum.decompose (ProjectiveSpace.grading R n) f d) = 0

namespace Vanishes

end Vanishes

/-- A homogeneous ideal cuts out a closed subscheme of standard projective space when, on
every standard coordinate chart, its ordinary localization equals the chart's defining ideal. -/
def IdealSpec
    (n : ℕ) (Z : (ProjectiveSpace.scheme R n).IdealSheafData)
    (I : HomogeneousIdeal (ProjectiveSpace.grading R n)) : Prop :=
  ∀ i : Fin (n + 1),
    Ideal.map (ProjectiveSpace.coordinateAwayToLocalization (R := R) n i)
      (Ideal.comap (ProjectiveSpace.coordinateBasicOpenIsoAway (R := R) n i).hom.hom
        (Z.ideal
          ((ProjectiveSpace.coordinateBasicOpen (R := R) n i :
            (ProjectiveSpace.scheme R n).affineOpens)))) =
    Ideal.map
      (algebraMap (MvPolynomial (Fin (n + 1)) R)
        (ProjectiveSpace.coordinateLocalizationAway (R := R) n i))
      I.toIdeal

end

end AlgebraicGeometry.ProjectiveSpace.ClosedSubscheme
