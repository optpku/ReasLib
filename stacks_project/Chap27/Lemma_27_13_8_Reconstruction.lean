/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import stacks_project.Chap27.Lemma_27_13_8_TwistedSections

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.TwistedSections

variable {R : Type u} [CommRing R] {n : ℕ}

/-- Restriction of module sheaves on projective space to the coordinate chart `D₊(T_i)`. -/
noncomputable abbrev coordinateRestrict (R : Type u) [CommRing R]
    (n : ℕ) (i : Fin (n + 1)) :=
  Scheme.Modules.restrictFunctor
    ((ProjectiveSpace.coordinateBasicOpen n i : (ProjectiveSpace.scheme R n).affineOpens).1.ι)

end AlgebraicGeometry.ProjectiveSpace.TwistedSections
