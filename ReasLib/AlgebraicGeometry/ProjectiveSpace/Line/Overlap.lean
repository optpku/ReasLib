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
# The standard overlap of the projective-line charts

This file owns the common basic open `D₊(XY)`, its homogeneous-localization coordinate ring, and
the inverse transition coordinates `Y / X` and `X / Y`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine

variable (R : Type u) [CommRing R]

/-- The common overlap of the two standard affine charts, canonically presented as `D₊(XY)`. -/
@[stacks 01JE "standard projective-line chart overlap"]
abbrev overlap : (scheme R).Opens :=
  ProjectiveSpace.basicOpen (R := R) 1 (x R * y R)

namespace Overlap

/-- The degree-zero homogeneous localization which is the coordinate ring of
`D₊(X) ∩ D₊(Y)`. -/
@[stacks 01JE "projective-line overlap ring"]
abbrev ring := HomogeneousLocalization.Away (grading R) (x R * y R)

/-- The `X`-chart coordinate `Y / X`, represented over the common denominator `XY`. -/
@[stacks 01JE "projective-line overlap X-chart coordinate"]
noncomputable def xChartCoordinate : ring R :=
  HomogeneousLocalization.Away.isLocalizationElem
    (SetLike.mul_mem_graded
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2)))
    (MvPolynomial.isHomogeneous_X R (1 : Fin 2))

/-- The `Y`-chart coordinate `X / Y`, represented over the common denominator `XY`. -/
@[stacks 01JE "projective-line overlap Y-chart coordinate"]
noncomputable def yChartCoordinate : ring R :=
  HomogeneousLocalization.Away.isLocalizationElem
    (SetLike.mul_mem_graded
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2)))
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2))

/-- The canonical isomorphism from the degree-zero homogeneous localization away from `XY` to
sections on the common overlap. -/
@[stacks 01JE "projective line chart overlap isomorphism"]
noncomputable def sectionsIso :
    CommRingCat.of (ring R) ≅ Γ(scheme R, overlap R) :=
  Proj.basicOpenIsoAway (grading R) (x R * y R)
    (SetLike.mul_mem_graded
      (MvPolynomial.isHomogeneous_X R (0 : Fin 2))
      (MvPolynomial.isHomogeneous_X R (1 : Fin 2)))
    (Nat.zero_lt_succ 1)

/-- The forward map of the canonical common-overlap sections isomorphism. -/
@[stacks 01JE "projective line chart overlap comparison"]
noncomputable abbrev sectionsComparison :
    CommRingCat.of (ring R) ⟶ Γ(scheme R, overlap R) :=
  (sectionsIso R).hom

end Overlap
end AlgebraicGeometry.ProjectiveLine
