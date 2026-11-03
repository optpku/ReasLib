/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve

/-!
# Contractions of exceptional curves

This module records the geometric property that a morphism contracts an exceptional curve by
realizing its source as the blowup of a regular two-dimensional closed point.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace IsContraction

variable {X Y : Scheme.{u}} [IsNoetherian X] {E : X.IdealSheafData}
   {b : X ⟶ Y} {y : closedPoints Y}

end IsContraction

end AlgebraicGeometry
