/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Cartesian étale systems over a diagram of schemes

An object of `lim_i X_{i,étale}` is a family of étale morphisms `U_i ⟶ X_i` whose transition
squares are cartesian. Pullback from `X.Etale` and the canonical coproduct comparison
`∐ X_i ⟶ X` are the comparison data for scheme-to-algebraic-space colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Scheme

universe u v

/-- A cartesian étale system over a diagram `D : J ⥤ Over S` is a family of schemes `U_i` with
étale maps `U_i ⟶ X_i` and cartesian transition squares. -/
structure CartesianEtaleSystem {J : Type v} [Category.{v} J] {S : Scheme.{u}}
    (D : J ⥤ Over S) where
  /-- The diagram of schemes `i ↦ U_i`. -/
  functor : J ⥤ Scheme.{u}
  /-- The natural family of morphisms `U_i ⟶ X_i`. -/
  π : functor ⟶ D ⋙ Over.forget S
  /-- Each morphism `U_i ⟶ X_i` is étale. -/
  etale : ∀ i, Etale (π.app i)
  /-- Each transition square is a pullback. -/
  isPullback : ∀ {i j : J} (hij : i ⟶ j),
    IsPullback (functor.map hij) (π.app i) (π.app j) (D.map hij).left

variable {J : Type v} [Category.{v} J] {S : Scheme.{u}} {D : J ⥤ Over S}

/-- The comparison morphism of pullbacks `X_i ×_X U ⟶ X_j ×_X U` along `hij : i ⟶ j`. -/
def etalePullbackMap (c : Cocone D) {U : Scheme.{u}} (f : U ⟶ c.pt.left) {i j : J}
    (hij : i ⟶ j) :
    pullback (c.ι.app i).left f ⟶ pullback (c.ι.app j).left f :=
  pullback.map (c.ι.app i).left f (c.ι.app j).left f
    (D.map hij).left (𝟙 U) (𝟙 c.pt.left)
    ((Category.comp_id (c.ι.app i).left).trans
      (congrArg (fun φ : D.obj i ⟶ c.pt ↦ φ.left) (c.w hij).symm))
    ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- The canonical morphism `∐ X_i ⟶ X` induced by a cocone in `Over S`. -/
def coproductToColimit [Small.{u} J] (c : Cocone D) :
    (∐ fun i : J ↦ (D.obj i).left) ⟶ c.pt.left :=
  Sigma.desc fun i ↦ (c.ι.app i).left

end AlgebraicGeometry.Scheme
