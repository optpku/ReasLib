/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData
import StacksCheckRecall

open CategoryTheory

universe u v

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/- Definition 35.34.1: the category of descent data relative to a scheme morphism
`f : X ⟶ S`. Its specialization to `PUnit.{v + 1}` is canonical, while `Chosen` exposes
the textbook presentation using chosen pullbacks. -/

