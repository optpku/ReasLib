/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Comparing pullbacks to a stalk spectrum

A commutative square with vertical maps `f' : X' ⟶ S'` and `f : X ⟶ S`
induces `Scheme.Hom.stalkPullbackMap` at each point of `S'`. It compares
the pullback of `f'` along the spectrum of the local ring at that point
with the pullback of `f` along the composite from the same spectrum to
`S'` and then to `S`. The comparison is a morphism over the common
stalk spectrum.
-/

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
