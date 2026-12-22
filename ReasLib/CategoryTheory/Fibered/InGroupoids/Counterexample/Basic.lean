/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Fibers

/-!
# Small base category for fibred-in-groupoids counterexamples

The walking composable pair is kept as explicit finite data because the two counterexamples in
this directory expose its named arrows and their lifts.  It is a neutral support object rather
than a chapter-specific presentation.
-/

@[expose] public section

namespace CategoryTheory

namespace Functor.IsFibered.InGroupoids.Counterexample

/-- The three objects of the walking composable pair `A ⟶ B ⟶ T`. -/
inductive WalkingComposablePair where
  | A | B | T

namespace WalkingComposablePair

/-- The arrows of the walking composable pair: identities, `f : A ⟶ B`, `g : B ⟶ T`, and
`h = f ≫ g : A ⟶ T`. -/
inductive Hom : WalkingComposablePair → WalkingComposablePair → Type where
  | id (X : WalkingComposablePair) : Hom X X
  | f : Hom .A .B
  | g : Hom .B .T
  | h : Hom .A .T

namespace Hom

/-- Explicit composition in the walking composable pair. -/
def comp : {X Y Z : WalkingComposablePair} → Hom X Y → Hom Y Z → Hom X Z
  | _, _, _, id _, k => k
  | _, _, _, k, id _ => k
  | _, _, _, f, g => h

end Hom

end WalkingComposablePair

end Functor.IsFibered.InGroupoids.Counterexample

end CategoryTheory
