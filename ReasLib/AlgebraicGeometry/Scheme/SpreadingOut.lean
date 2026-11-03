/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.GermInjective

@[expose] public section

/-!
# Spreading Out Scheme Morphisms

Uniqueness and existence of scheme morphisms on open neighborhoods from their behavior on
stalks.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace SpreadingOut

variable {X Y S : Scheme.{u}} (sX : X ⟶ S) (sY : Y ⟶ S)

end SpreadingOut

end AlgebraicGeometry
