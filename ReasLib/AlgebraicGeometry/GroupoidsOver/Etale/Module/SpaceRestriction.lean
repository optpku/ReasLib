/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Etale
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange

/-! # Restriction of flat-base-change modules to algebraic spaces -/

@[expose] public section
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.AlgebraicSpace
open scoped Bicategory

noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver.LQCohFbc

variable {S : Scheme.{u}} {X : GroupoidsOver S} 
variable {A : AlgebraicSpace S} 

open CategoryTheory.Limits CategoryTheory.Sheaf.InternalModule

variable {B : AlgebraicSpace S} (h : A ⟶ B) 

end AlgebraicGeometry.GroupoidsOver.LQCohFbc
