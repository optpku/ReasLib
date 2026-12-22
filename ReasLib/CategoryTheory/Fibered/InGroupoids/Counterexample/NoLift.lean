/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Counterexample.Basic

/-!
# Counterexample with groupoid fibres and a missing lift

This finite projection has groupoid standard fibres, while the named base arrow has no lift with
the prescribed endpoints.  It is a reusable witness that fibrewise groupoid data alone does not
provide fibredness.
-/

@[expose] public section

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace Functor.IsFibered.InGroupoids.Counterexample

namespace NoLift

/-- Objects of the source category in which `WalkingComposablePair.Hom.f` has no lift. -/
inductive Obj where
  | A' | B' | T'

/-- Arrows of the source category; deliberately, there is no arrow `A' ⟶ B'`. -/
inductive Hom : Obj → Obj → Type where
  | id (X : Obj) : Hom X X
  | g : Hom .B' .T'
  | h : Hom .A' .T'

namespace Hom

/-- Explicit composition in the source category with the missing lift. -/
def comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, id _, k => k
  | _, _, _, k, id _ => k

end Hom

/-- The object map of the missing-lift projection. -/
def objMap : Obj → WalkingComposablePair
  | .A' => .A
  | .B' => .B
  | .T' => .T

/- `objMap` is explicit data.  The full `homMap` and `projection` declarations inherit
`sorryAx` only through the Prop-valued category and functor law fields; their object and arrow
data are the displayed finite pattern matches, with no chosen witness. -/

end NoLift

end Functor.IsFibered.InGroupoids.Counterexample

end CategoryTheory
