/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AlternatingCech.Cohomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AlternatingCech.OffDiagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.CharacterTwist

/-!
# Sign-twisted cohomology of off-diagonal quotients

The sign-character twist on a free symmetric-group quotient describes the
first page of the alternating Čech spectral sequence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
