/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Points of scheme pullbacks

For schemes `X` and `Y` over `S`, a pair of points `x ∈ X` and `y ∈ Y`
lifts to a point of the scheme fiber product `X ×ₛ Y` exactly when the two
points have the same image in `S`. The theorem `exists_point_iff` gives this
criterion for the two projections of the pullback.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Pullback

variable {X Y S : Scheme.{u}}

/-- Prescribed points of two schemes over a common base lift to their scheme pullback exactly
when their images in the base agree. -/
theorem exists_point_iff (f : X ⟶ S) (g : Y ⟶ S) (x : X) (y : Y) :
    (∃ z : (pullback f g : Scheme), pullback.fst f g z = x ∧ pullback.snd f g z = y) ↔
      f x = g y := by
  constructor
  · rintro ⟨z, hzx, hzy⟩
    rw [← hzx, ← hzy]
    exact congr($(pullback.condition (f := f) (g := g)) z)
  · exact exists_preimage_pullback (f := f) (g := g) x y

end AlgebraicGeometry.Scheme.Pullback

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
