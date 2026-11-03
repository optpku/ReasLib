/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase.Identity
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Evaluation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KernelPair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Symmetry.Swap
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-! # Kernel-pair groupoids in algebraic spaces -/

@[expose] public section

-- Public constructions retain their private coordinate data in their explicit bodies.
set_option backward.privateInPublic true
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Bicategory
open FiberedCategoryOver.Groupoids BasedNatIso
open scoped Bicategory
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X U : GroupoidsOver S} (f : U ⟶ X)

