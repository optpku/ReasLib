/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Natural transformations between full-subcategory lifts

A natural transformation between ambient functors lifts canonically when
both functors take values in the same full subcategory.  This file supplies
the 2-cell counterpart of `ObjectProperty.lift` and its basic computation and
functoriality laws.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (P : ObjectProperty D)

/-- The natural transformation between full-subcategory lifts induced by an
ambient natural transformation. -/
@[stacks 001D "natural transformations between full-subcategory lifts"]
def liftNatTrans
    {F G : C ⥤ D} (hF : ∀ X, P (F.obj X)) (hG : ∀ X, P (G.obj X))
    (α : F ⟶ G) : P.lift F hF ⟶ P.lift G hG :=
  (P.fullyFaithfulι.whiskeringRight C).preimage α

/-- The natural isomorphism between full-subcategory lifts induced by an
ambient natural isomorphism. -/
@[stacks 001D "natural isomorphisms between full-subcategory lifts"]
def liftNatIso
    {F G : C ⥤ D} (hF : ∀ X, P (F.obj X)) (hG : ∀ X, P (G.obj X))
    (e : F ≅ G) : P.lift F hF ≅ P.lift G hG :=
  (P.fullyFaithfulι.whiskeringRight C).preimageIso e

end CategoryTheory.ObjectProperty
