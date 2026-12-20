/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
import Mathlib.Tactic.CrossRefAttribute

/-!
# The affine complement of one in the projective line

This file owns the non-coordinate chart `D₊(Y - X)`, its explicit affine-line presentation, and
its relation to the standard points `0`, `∞`, and `1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine

section CommRing

variable (R : Type u) [CommRing R]

/-- The affine open `D₊(Y - X)` on the projective line. -/
@[stacks 01JE "standard affine complement of one"]
abbrev awayOne : (scheme R).Opens :=
  ProjectiveSpace.basicOpen (R := R) 1 (y R - x R)

namespace AwayOne

/-- The degree-zero homogeneous localization defining `D₊(Y - X)`. -/
@[stacks 01JE "complement-of-one section ring"]
abbrev ring := HomogeneousLocalization.Away (grading R) (y R - x R)

/-- The ordinary localization of the homogeneous coordinate ring away from `Y - X`. -/
@[stacks 01JE "complement-of-one ordinary localization"]
abbrev localization := Localization.Away (y R - x R)

/-- The canonical map from the degree-zero homogeneous localization to the ordinary
localization. -/
@[stacks 01JE "complement-of-one localization comparison"]
abbrev toLocalization : ring R →+* localization R :=
  algebraMap (ring R) (localization R)

/-- The coefficient map into the degree-zero localization away from `Y - X`. -/
@[stacks 01JE "complement-of-one coefficient map"]
abbrev coefficientMap : R →+* ring R :=
  (HomogeneousLocalization.fromZeroRingHom
      (grading R) (Submonoid.powers (y R - x R))).comp
    (algebraMap R (grading R 0))

/-- The polynomial coordinate on the affine-line model of `D₊(Y - X)`. -/
@[stacks 01JE "complement-of-one affine coordinate"]
abbrev affineCoordinate : MvPolynomial (ULift.{u} (Fin 1)) R :=
  MvPolynomial.X (ULift.up (0 : Fin 1))

/-- Dehomogenization along `Y - X`, determined by `X ↦ s` and `Y ↦ s + 1`. -/
@[stacks 01JE "complement-of-one dehomogenization"]
noncomputable def dehomogenize :
    MvPolynomial (Fin 2) R →+* MvPolynomial (ULift.{u} (Fin 1)) R :=
  MvPolynomial.eval₂Hom (algebraMap R (MvPolynomial (ULift.{u} (Fin 1)) R)) fun i ↦
    if i = (0 : Fin 2) then affineCoordinate R else affineCoordinate R + 1

/-- The affine coordinate `s = X / (Y - X)` in the degree-zero homogeneous localization. -/
@[stacks 01JE "complement-of-one localized coordinate"]
noncomputable def coordinate : ring R :=
  HomogeneousLocalization.Away.isLocalizationElem
    (sub_mem
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2))

/-- The polynomial map sending the affine variable to `X / (Y - X)`. -/
@[stacks 01JE "complement-of-one chart homomorphism"]
noncomputable def chartHom : MvPolynomial (ULift.{u} (Fin 1)) R →+* ring R :=
  MvPolynomial.eval₂Hom (coefficientMap R) fun _ ↦ coordinate R

/-- The canonical homogeneous-localization identification of the section ring on
`D₊(Y - X)`. -/
@[stacks 01JE "affine complement of one localized sections"]
noncomputable def ringSectionsIso :
    CommRingCat.of (ring R) ≅ Γ(scheme R, awayOne R) :=
  Proj.basicOpenIsoAway (grading R) (y R - x R)
    (sub_mem
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
    Nat.zero_lt_one

/-- The forward map of the homogeneous-localization section-ring identification. -/
@[stacks 01JE "affine complement of one localized sections comparison"]
noncomputable abbrev ringSectionsComparison :
    CommRingCat.of (ring R) ⟶ Γ(scheme R, awayOne R) :=
  (ringSectionsIso R).hom

end AwayOne

/-- The affine open `D₊(Y - X)` bundled with its affineness. -/
@[stacks 01JE "affine complement of one in the projective line"]
noncomputable def awayOneAffine : (scheme R).affineOpens :=
  ⟨awayOne R,
    Proj.isAffineOpen_basicOpen (grading R) (y R - x R)
      (sub_mem
        (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
        (MvPolynomial.isHomogeneous_X R (0 : Fin 2)))
      Nat.zero_lt_one⟩

end CommRing

section Field

variable (k : Type u) [Field k]

end Field
end AlgebraicGeometry.ProjectiveLine
