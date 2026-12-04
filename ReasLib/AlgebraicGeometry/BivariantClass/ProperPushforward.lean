/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Proper.Over

/-!
# Cartesian squares for bivariant proper pushforward

`properPushforwardSquare` pastes the pullback square of `f : X ⟶ Y` along
`Y' ⟶ Y` with a given cartesian square for `g : Y ⟶ T`. The resulting
cartesian square for `f ≫ g` gives the base change used to evaluate a bivariant
class in the proper pushforward construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- Pasting the base-change square of `f` with a cartesian square for `g` gives the
cartesian square used to evaluate a bivariant class on `f ≫ g`. -/
theorem properPushforwardSquare
    {S : Scheme.{u}} {X Y T Y' T' : Over S}
    (f : X ⟶ Y) (g : Y ⟶ T) (i : Y' ⟶ Y) (g' : Y' ⟶ T') (h : T' ⟶ T)
    (square : IsPullback i.left g'.left g.left h.left) :
    IsPullback (pullback.fst f i).left (pullback.snd f i ≫ g').left
      (f ≫ g).left h.left := by
  exact ((IsPullback.of_hasPullback f i).map (Over.forget S)).paste_vert square

end AlgebraicGeometry.BivariantClass
