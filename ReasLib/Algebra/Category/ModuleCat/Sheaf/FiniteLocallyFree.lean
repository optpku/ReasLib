/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Locally Free Sheaves of Modules

This file adds the finite refinement of Mathlib's `SheafOfModules.IsLocallyFree`. The owner is
formulated for modules over an arbitrary sheaf of rings; commutativity and restriction to slice
sites belong to downstream geometric APIs.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {R : Sheaf J RingCat.{w}}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A sheaf of modules is finite locally free when it has local-free data whose local bases
are finite. -/
@[stacks 03DL "(2)", stacks 01C6 "(2)"]
class IsFiniteLocallyFree (M : SheafOfModules.{w} R) : Prop where
  /-- A common local-generator witness for local freeness and finite generation. -/
  exists_data :
    ∃ q : M.LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧ q.IsFiniteType

namespace IsFiniteLocallyFree

end IsFiniteLocallyFree

end SheafOfModules
