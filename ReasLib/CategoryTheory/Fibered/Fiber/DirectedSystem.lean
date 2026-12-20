/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Fibre Hom-diagrams over inverse systems

Restriction in a fibred category gives canonical stage comparisons, diagrams of
fibre Hom-types on final segments, and cocones over inverse-system cone points.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uB uE vB vE uI

namespace CategoryTheory.Functor.Fiber.DirectedSystem

variable {B : Type uB} {E : Type uE} [Category.{vB} B] [Category.{vE} E]

/-- The bonding map from a later stage to an earlier stage of an inverse system. -/
def stageHom {I : Type uI} [Preorder I] {D : OrderDual I ⥤ B} {i i' : I}
    (hi : i ≤ i') : D.obj i' ⟶ D.obj i :=
  D.map (homOfLE (OrderDual.toDual_le_toDual.mpr hi))

variable (p : E ⥤ B) [p.IsFibered]

end CategoryTheory.Functor.Fiber.DirectedSystem
