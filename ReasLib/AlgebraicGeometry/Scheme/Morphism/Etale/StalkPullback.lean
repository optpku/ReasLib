/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Over

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The canonical morphism between stalk-spectrum base changes induced by a
commutative square of schemes. -/
noncomputable def stalkPullbackMap {X' S' X S : Scheme.{u}}
    (f' : X' ⟶ S') (i : X' ⟶ X) (g : S' ⟶ S) (f : X ⟶ S)
    (sq : CommSq i f' f g) (s' : S') :
    pullback f' (S'.fromSpecStalk s') ⟶
      pullback f (S'.fromSpecStalk s' ≫ g) :=
  pullback.map f' (S'.fromSpecStalk s') f (S'.fromSpecStalk s' ≫ g)
    i (𝟙 _) g sq.w.symm (Category.id_comp _).symm

end AlgebraicGeometry.Scheme.Hom
