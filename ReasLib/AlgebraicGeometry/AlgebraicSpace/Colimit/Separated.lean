/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.IsLimit
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct.Cocone
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.CartesianSystem
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SeparatedOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-! # Colimits of algebraic spaces separated over a base -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u v
namespace AlgebraicGeometry.AlgebraicSpace
variable {J : Type v} [Category.{v} J] {S : Scheme.{u}} {B : AlgebraicSpace S}
variable {D : J ⥤ Over B}

end AlgebraicGeometry.AlgebraicSpace
