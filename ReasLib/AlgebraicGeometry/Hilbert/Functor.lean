/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

/-!
# The Hilbert functor of finite locally free subschemes

This file defines the points and base-change maps of the Hilbert functor of
degree-`d` finite locally free closed subschemes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Hilbert

variable {S : Scheme.{u}}

/-- The canonical map `X ×ₛ T' ⟶ X ×ₛ T` induced by a morphism `T' ⟶ T` over `S`. -/
def fiberMap (X : Over S) {T T' : Over S} (h : T' ⟶ T) :
    pullback X.hom T'.hom ⟶ pullback X.hom T.hom :=
  pullback.map X.hom T'.hom X.hom T.hom (𝟙 X.left) h.left (𝟙 S)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans h.w.symm)

/-- A degree-`d` Hilbert point of `X` over `T`: a closed subscheme of `X ×ₛ T`
whose structure morphism to `T` is finite locally free of rank `d`. -/
structure Point.{v} {S : Scheme.{v}} (X : Over S) (d : ℕ) (T : Over S) : Type v where
  /-- The ideal sheaf defining the closed subscheme of `X ×ₛ T`. -/
  ideal : (pullback X.hom T.hom).IdealSheafData
  /-- The closed subscheme is finite locally free of rank `d` over `T`. -/
  finiteLocallyFree : IsFiniteLocallyFreeOfRank
    (ideal.subschemeι ≫ pullback.snd X.hom T.hom) d

namespace Point

/-- Construct a Hilbert point from its ideal sheaf and finite-locally-free rank condition. -/
def ofIdeal (X : Over S) (d : ℕ) (T : Over S)
    (ideal : (pullback X.hom T.hom).IdealSheafData)
    (finiteLocallyFree : IsFiniteLocallyFreeOfRank
      (ideal.subschemeι ≫ pullback.snd X.hom T.hom) d) : Point X d T where
  ideal := ideal
  finiteLocallyFree := finiteLocallyFree

/-- The structure morphism from the closed subscheme represented by a Hilbert point to `T`. -/
def structureMap {X T : Over S} {d : ℕ} (p : Point X d T) :
    p.ideal.subscheme ⟶ T.left :=
  p.ideal.subschemeι ≫ pullback.snd X.hom T.hom

end Point

end AlgebraicGeometry.Hilbert
