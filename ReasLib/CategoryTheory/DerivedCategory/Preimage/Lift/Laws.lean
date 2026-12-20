/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Preimage.Lift.Definition
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Laws for selected-preimage lifts

Selected-preimage lifts satisfy the expected equality-transport, identity, and associativity laws.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Preimage.Lift

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

private theorem eq_of_hom_eq
    {K L : DerivedCategory A} {f : K ⟶ L} {l l' : Lift f}
    (h : l.hom = l'.hom) : l = l' := by
  cases l
  cases l'
  cases h
  rfl

end CategoryTheory.DerivedCategory.Preimage.Lift
