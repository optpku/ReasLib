/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Comparison maps between scheme pullbacks

Given `X ⟶ Y`, `V ⟶ Y`, and `e : V' ⟶ V`, the map `baseChangeMap` is the
canonical morphism `X ×ᵧ V' ⟶ X ×ᵧ V`, with `V'` viewed over `Y` by composition.
Its composites with the projections to `X` and `V` are the original projection
to `X` and the projection to `V'` followed by `e`, respectively.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pullback

/-- The canonical comparison morphism from the pullback over an étale
neighbourhood to the original pullback. -/
noncomputable def baseChangeMap {X Y V V' : Scheme.{u}}
    (f : X ⟶ Y) (g : V ⟶ Y) (e : V' ⟶ V) :
    pullback f (e ≫ g) ⟶ pullback f g :=
  pullback.map f (e ≫ g) f g (𝟙 X) e (𝟙 Y)
    ((Category.comp_id f).trans (Category.id_comp f).symm)
    (Category.comp_id (e ≫ g))

end AlgebraicGeometry.Scheme.Pullback
