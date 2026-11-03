/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Counterexample.NoLift
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Counterexample.TwoLifts
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory.Functor.IsFibered.InGroupoids.Counterexample

open CategoryTheory.Functor

/- Example 4.35.5 (1): the missing-lift projection has groupoid standard fibres. -/

/- Example 4.35.5 (2): `WalkingComposablePair.Hom.f` has no lift from `NoLift.Obj.A'` to
`NoLift.Obj.B'`. -/

/- Example 4.35.5 (3): the competing-lifts projection has groupoid standard fibres. -/

/- Example 4.35.5 (4): `TwoLifts.Hom.f₁` is a lift of the named base arrow. -/

/- Example 4.35.5 (5): `TwoLifts.Hom.f₂` is a lift of the named base arrow. -/

/- Example 4.35.5 (6): the two named lifts are distinct. -/
@[stacks 02C4 "(6)"]
#check (TwoLifts.f₁_ne_f₂ :
  (TwoLifts.Hom.f₁ : TwoLifts.Hom TwoLifts.Obj.A' TwoLifts.Obj.B') ≠
    TwoLifts.Hom.f₂)

end CategoryTheory.Functor.IsFibered.InGroupoids.Counterexample
