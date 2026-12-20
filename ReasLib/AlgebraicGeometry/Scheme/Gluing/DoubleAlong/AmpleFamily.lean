/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Gluing.DoubleAlong.AffineSpace
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Ample families on the affine line with doubled origin
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.DoubledOrigin

/-- The polynomial coordinate, viewed as a unit on the punctured affine-line overlap. -/
noncomputable def overlapCoordinateUnit (k : Type u) [Field k] :
    (Localization.Away (coordinate k 1 0))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (coordinate k 1 0)).unit

/-- A polynomial pair is compatible with the degree-`n` overlap transition when multiplication
by the `n`th integral power of the overlap coordinate carries the first polynomial to the
second. -/
def IsTransitionPair (k : Type u) [Field k] (n : ℤ)
    (f g : coordinateRing k 1) : Prop :=
  ((((overlapCoordinateUnit k) ^ n :
        (Localization.Away (coordinate k 1 0))ˣ) :
      Localization.Away (coordinate k 1 0)) *
    algebraMap (coordinateRing k 1) (Localization.Away (coordinate k 1 0)) f) =
      algebraMap (coordinateRing k 1) (Localization.Away (coordinate k 1 0)) g

end AlgebraicGeometry.DoubledOrigin
