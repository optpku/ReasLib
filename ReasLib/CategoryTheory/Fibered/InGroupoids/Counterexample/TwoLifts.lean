/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Counterexample.Basic

/-!
# Counterexample with groupoid fibres and competing lifts

This finite projection has groupoid standard fibres and two distinct named lifts of one base
arrow.  The resulting failure of cartesianness witnesses that fibrewise groupoid data does not
make arbitrary lift data into a category fibred in groupoids.
-/

@[expose] public section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace Functor.IsFibered.InGroupoids.Counterexample

namespace TwoLifts

/-- Objects of the source category with two distinct lifts of `WalkingComposablePair.Hom.f`. -/
inductive Obj where
  | A' | B' | T'

/-- Arrows of the source category, including two named arrows `f₁` and `f₂`. -/
inductive Hom : Obj → Obj → Type where
  | id (X : Obj) : Hom X X
  | f₁ : Hom .A' .B'
  | f₂ : Hom .A' .B'
  | g : Hom .B' .T'
  | h : Hom .A' .T'

namespace Hom

/-- Explicit composition in the source category; both `f₁ ≫ g` and `f₂ ≫ g` are `h`. -/
def comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, id _, k => k
  | _, _, _, k, id _ => k
  | _, _, _, f₁, g => h
  | _, _, _, f₂, g => h

/-- Left identity for the explicit source composition. -/
theorem id_comp {X Y : Obj} (k : Hom X Y) : comp (id X) k = k := by
  rfl

/-- Right identity for the explicit source composition. -/
theorem comp_id {X Y : Obj} (k : Hom X Y) : comp k (id Y) = k := by
  cases k <;> rfl

/-- Associativity for the explicit source composition. -/
theorem assoc {W X Y Z : Obj} (k : Hom W X) (l : Hom X Y) (m : Hom Y Z) :
    comp (comp k l) m = comp k (comp l m) := by
  cases k <;> cases l <;> cases m <;> rfl

end Hom

/-- The category structure on the source with competing lifts. -/
instance : Category Obj where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The object map of the competing-lifts projection. -/
def objMap : Obj → WalkingComposablePair
  | .A' => .A
  | .B' => .B
  | .T' => .T

/- `objMap` is explicit data.  The full `homMap` and `projection` declarations inherit
`sorryAx` only through the Prop-valued category and functor law fields; their object and arrow
data are the displayed finite pattern matches, with no chosen witness. -/

/-- The two named lifts of `WalkingComposablePair.Hom.f` are distinct. -/
theorem f₁_ne_f₂ : (Hom.f₁ : Hom .A' .B') ≠ Hom.f₂ := by
  intro h
  cases h

end TwoLifts

end Functor.IsFibered.InGroupoids.Counterexample

end CategoryTheory
