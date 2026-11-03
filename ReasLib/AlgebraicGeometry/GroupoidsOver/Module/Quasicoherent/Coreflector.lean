/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChosenPresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent.Reconstruction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module.SpaceRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth.Flat

/-! # The quasi-coherent coreflector for modules with flat base change -/

@[expose] public section
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.GroupoidAlgebraicSpace AlgebraicGeometry.AlgebraicStack
open scoped Bicategory

noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver
