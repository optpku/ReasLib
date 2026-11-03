/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Derived.Restriction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally given derived module sheaves and their global solutions
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe z u v w uB vB

namespace SheafOfModules.Derived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J RingCat.{w})
variable [abelianOver : ∀ U : C, Abelian (SheafOfModules.{z} (O.over U))]

variable {B : Type uB} [Category.{vB} B]

variable [abelian : Abelian (SheafOfModules.{z} O)]

namespace Solution

end Solution
end SheafOfModules.Derived
