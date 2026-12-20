/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing morphisms out of coproducts

A morphism out of an indexed coproduct restricts along any map of index types.  This file owns
that map and its basic computation rules, independently of any particular use of subfamilies.
-/

@[expose] public section

universe v u i j k

open CategoryTheory

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

noncomputable section

/-- Restrict a morphism out of an indexed coproduct along a map of index types. -/
@[stacks 0D07 "(1), restricted coproduct morphism"]
def Sigma.descReindex {ι : Type i} {κ : Type j}
    (F : ι → C) [HasCoproduct F] {X : C}
    (π : (∐ F) ⟶ X) (e : κ → ι) [HasCoproduct (fun a ↦ F (e a))] :
    (∐ fun a ↦ F (e a)) ⟶ X :=
  Sigma.map' e (fun _ ↦ 𝟙 _) ≫ π

end

end CategoryTheory.Limits
