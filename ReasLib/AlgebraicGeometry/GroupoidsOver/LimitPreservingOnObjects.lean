/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Order.Directed
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell

/-!
# Limit preserving on objects

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` is limit preserving
on objects when every directed affine inverse-limit problem admits a solution making the
restriction square commute.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open CategoryTheory.Functor
open CategoryTheory.Functor.Fiber
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects

variable {S : Scheme.{u}}

/-- The bonding map `U_{i'} ⟶ U_i` of a directed inverse system, for `i ≤ i'`. -/
def stageHom {I : Type u} [Preorder I] {D : OrderDual I ⥤ Over S} {i i' : I}
    (hi : i ≤ i') : D.obj i' ⟶ D.obj i :=
  D.map (homOfLE (OrderDual.toDual_le_toDual.mpr hi))

variable {X Y : GroupoidsOver S} {p : X ⟶ Y}
variable {I : Type u} [Preorder I] {D : OrderDual I ⥤ Over S} {c : Cone D} {i : I}

end AlgebraicGeometry.Groupoids.Hom.LimitPreservingOnObjects

namespace AlgebraicGeometry.Groupoids.Hom

open LimitPreservingOnObjects

namespace LimitPreservingOnObjects

end LimitPreservingOnObjects

end AlgebraicGeometry.Groupoids.Hom
