/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Actual kernel sections and their geometric pullback generators -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.Sheaf.InternalModule
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Hom.Conormal
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Hom.Conormal
