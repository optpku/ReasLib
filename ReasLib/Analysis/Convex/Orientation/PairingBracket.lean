module

public import ReasLib.Analysis.Convex.Orientation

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
