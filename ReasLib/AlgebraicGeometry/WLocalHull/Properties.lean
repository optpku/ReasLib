/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.Algebra.WLocalHull.Properties
public import ReasLib.AlgebraicGeometry.WLocalHull.Limit

/-!
# Geometry of the affine w-local hull

The canonical affine w-local hull has a reduced closed subscheme whose points
map bijectively to the original spectrum. Its image is the set of closed points,
and every hull point specializes uniquely to a point of that image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat
open Algebra.WLocalHull

noncomputable section

universe u

namespace AlgebraicGeometry.WLocal.Construction

variable (A : Type u) [CommRing A]

end AlgebraicGeometry.WLocal.Construction
