/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal

/-!
# Étale-local properties of morphisms of algebraic spaces

A property of morphisms of schemes that is étale local on source-and-target
lifts to morphisms of algebraic spaces by requiring the original property on
the top arrow of every commutative square with étale vertical arrows from
schemes. If the original property is stable under composition, so is its lift.

A property of morphisms of schemes that is étale local on the target lifts to a
morphism of algebraic spaces by asking that every étale scheme pullback of the
morphism has the original property. For representable morphisms this may
equivalently be tested on a single surjective étale scheme pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The source-and-target étale-local lift of a scheme-morphism property `P`:
every commutative square with étale vertical arrows from schemes has top arrow
satisfying `P`. When `P` is étale local on source-and-target, this is equivalent
to the existence of such a square with surjective left vertical arrow and top
arrow satisfying `P`. -/
def etaleLocal {S : Scheme.{u}} (P : MorphismProperty Scheme.{u}) :
    MorphismProperty (AlgebraicSpace S) :=
  fun {X Y} f =>
    ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
      (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
      (over (@AlgebraicGeometry.Etale)).presheaf a →
        (over (@AlgebraicGeometry.Etale)).presheaf b →
          a ≫ f = yoneda.map h ≫ b → P h.left

/-- A morphism of algebraic spaces has the source-and-target étale-local lift
of `P` if and only if every commutative square with étale vertical arrows from
schemes has top arrow satisfying `P`. -/
theorem etaleLocal_iff {S : Scheme.{u}} {P : MorphismProperty Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    etaleLocal P f ↔
      ∀ {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
        (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
        (over (@AlgebraicGeometry.Etale)).presheaf a →
          (over (@AlgebraicGeometry.Etale)).presheaf b →
            a ≫ f = yoneda.map h ≫ b → P h.left :=
  Iff.rfl

/-- The top arrow of an étale scheme square over a morphism having the
source-and-target étale-local lift of `P` satisfies `P`. -/
theorem etaleLocal_spec {S : Scheme.{u}} {P : MorphismProperty Scheme.{u}}
    {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (hf : etaleLocal P f) {U V : Over S}
    (a : yoneda.obj U ⟶ X.functorOfPoints) (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (h : U ⟶ V) (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
    (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
    (w : a ≫ f = yoneda.map h ≫ b) : P h.left :=
  hf a b h ha hb w

/-- The lift of a scheme-morphism property `P` that is étale local on the target
to a morphism of algebraic spaces over `S`: every represented pullback along an
étale morphism from a scheme to the target has the original property. -/
def etaleLocalOnTarget {S : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∀ {V W : Over S} (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (fst : yoneda.obj W ⟶ X.functorOfPoints) (snd : W ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf b →
      IsPullback fst (yoneda.map snd) f b → P snd.left

namespace etaleLocalOnTarget

/-- There is an étale morphism from a scheme to the target which is étale-locally
surjective, together with a represented pullback whose projection has property
`P`. -/
def existsSurjectivePullback {S : Scheme.{u}} (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∃ (V W : Over S) (b : yoneda.obj V ⟶ Y.functorOfPoints)
    (fst : yoneda.obj W ⟶ X.functorOfPoints) (snd : W ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf b ∧
      Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) b ∧
        IsPullback fst (yoneda.map snd) f b ∧ P snd.left

namespace existsSurjectivePullback

end existsSurjectivePullback

end etaleLocalOnTarget

end AlgebraicGeometry.AlgebraicSpace
