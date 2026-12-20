/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Orientation

/-!
# Oriented support values for pairings

For a real-valued pairing and a fixed second argument, the pairing bracket of a
set is the extended-real supremum or infimum of the pairing values on that set,
as selected by the orientation. The definition applies to arbitrary sets.
For evaluation against a linear functional, it recovers the support bracket of an
oriented convex set.
-/

@[expose] public section

/-- The upper or lower support value of a set for a real-valued pairing.
This also applies to fibers before convexity of the fiber has been established. -/
noncomputable def ConvexSetOrientation.pairingBracket {X Y : Type*}
    (pairing : X → Y → ℝ) (o : ConvexSetOrientation) (S : Set X) (y : Y) : EReal :=
  match o with
  | .supremum => sSup ((fun x => (pairing x y : EReal)) '' S)
  | .infimum => sInf ((fun x => (pairing x y : EReal)) '' S)

/-- Evaluating the pairing bracket of an oriented convex carrier at a linear functional
recovers the oriented support bracket. -/
theorem OrientedConvexSet.bracket_eq_pairingBracket {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : OrientedConvexSet E) (g : Module.Dual ℝ E) :
    C.bracket g = ConvexSetOrientation.pairingBracket
      (fun (x : E) (f : Module.Dual ℝ E) => f x) C.orientation C.carrier g := by
  cases C with
  | mk S h o => cases o <;> rfl
