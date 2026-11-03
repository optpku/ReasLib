/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ProjectionFormula
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.StructureModule
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalHomotopy

/-! # Structure-module projection formula along a closed immersion -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.DerivedCategory AlgebraicGeometry ComplexShape

noncomputable section

set_option backward.isDefEq.respectTransparency false
-- The cochain model and its laws remain private implementation details of the public comparison.
set_option backward.privateInPublic true

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.ClosedImmersion

variable {S : Scheme.{u}} {Z Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.ClosedImmersion

