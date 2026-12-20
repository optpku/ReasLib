/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Base change along a directed diagram of algebras

For a scheme over the spectrum of a commutative ring and a directed diagram of algebras
over that ring, this module defines base change to the spectrum of each stage and to
the spectrum of the colimit algebra. It constructs the structure maps to the base spectrum
and the two pullback projections for each base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AlgebraBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (A : CommRingCat.{u}) (B : I ⥤ CommRingCat.{u})
variable (σ : (Functor.const I).obj A ⟶ B)

/-- The structure map from the base ring to the colimit of a directed algebra diagram. -/
def fromBase [HasColimit B] : A ⟶ colimit B :=
  σ.app (Classical.arbitrary I) ≫ colimit.ι B (Classical.arbitrary I)

/-- The structure morphism from the spectrum of a stage algebra to the base spectrum. -/
def specMap (i : I) :
    Scheme.Spec.obj (op (B.obj i)) ⟶ Scheme.Spec.obj (op A) :=
  Scheme.Spec.map (σ.app i).op

/-- The structure morphism from the spectrum of the colimit algebra to the base spectrum. -/
def specColimitMap [HasColimit B] :
    Scheme.Spec.obj (op (colimit B)) ⟶ Scheme.Spec.obj (op A) :=
  Scheme.Spec.map (fromBase A B σ).op

/-- The base change of `X` along the spectrum of a stage algebra. -/
abbrev stage {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A)) (i : I) : Scheme.{u} :=
  pullback f (specMap A B σ i)

/-- The projection from a stage base change to `X`. -/
def projection {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A)) (i : I) :
    stage A B σ f i ⟶ X :=
  pullback.fst f (specMap A B σ i)

/-- The projection from a stage base change to the stage affine scheme. -/
def affineProjection {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A)) (i : I) :
    stage A B σ f i ⟶ Scheme.Spec.obj (op (B.obj i)) :=
  pullback.snd f (specMap A B σ i)

/-- The base change of `X` along the spectrum of the colimit algebra. -/
abbrev limit [HasColimit B] {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A)) : Scheme.{u} :=
  pullback f (specColimitMap A B σ)

/-- The projection from the colimit base change to `X`. -/
def limitProjection [HasColimit B] {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A)) :
    limit A B σ f ⟶ X :=
  pullback.fst f (specColimitMap A B σ)

/-- The projection from the colimit base change to the spectrum of the colimit algebra. -/
def limitAffineProjection [HasColimit B] {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A)) :
    limit A B σ f ⟶ Scheme.Spec.obj (op (colimit B)) :=
  pullback.snd f (specColimitMap A B σ)

end AlgebraicGeometry.Scheme.AlgebraBaseChange

end
