/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.ChartBaseChange

/-!
# Relative-spectrum evaluation after affine chart base change

A point of the actual section spectrum supplies its coefficient evaluation.
Its structural triangle supplies the scalar evaluation on an affine source
chart. The specified ring pushout and its canonical fiber inverse then give
the section map on that source chart.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.QcAlgebraUnder

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {E : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
