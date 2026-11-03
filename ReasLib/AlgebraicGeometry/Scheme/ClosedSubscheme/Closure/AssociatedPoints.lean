/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
public import ReasLib.AlgebraicGeometry.Scheme.EmbeddedPoints

@[expose] public section

namespace AlgebraicGeometry.Scheme

open TopologicalSpace

universe u

variable (X : Scheme.{u}) [IsLocallyNoetherian X]

end AlgebraicGeometry.Scheme
