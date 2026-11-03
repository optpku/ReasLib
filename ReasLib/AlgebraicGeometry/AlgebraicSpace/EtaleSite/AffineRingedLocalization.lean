/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AffineStructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AffineLocalization

/-!
# Structure sheaves under affine étale localization

For an étale morphism from an affine scheme, the canonical localization functor
identifies the affine structure sheaf with the restriction of the target structure sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {Y : AlgebraicSpace S} {U : Over S}

end AlgebraicGeometry.AlgebraicSpace
