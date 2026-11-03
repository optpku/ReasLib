/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallySmooth
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening
public import Mathlib.CategoryTheory.LiftingProperties.Basic

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FormallySmooth

variable {X S : Scheme.{u}} (f : X ⟶ S)

end AlgebraicGeometry.FormallySmooth
