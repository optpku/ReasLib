/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Groupoids in functors

This module bundles the object and arrow functors of a groupoid in functors on a
category, together with their structure maps and groupoid laws.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w

namespace CategoryTheory

/-- A groupoid in functors on `C` consists of object and arrow functors, structure maps,
and groupoid laws. In `pullback s t`, the first projection is the later arrow and the
second projection is the earlier arrow. -/
structure GroupoidInFunctors (C : Type u) [Category.{v} C] where
  /-- The functor of objects. -/
  U : C ⥤ Type w
  /-- The functor of arrows. -/
  R : C ⥤ Type w
  /-- The source map. -/
  s : R ⟶ U
  /-- The target map. -/
  t : R ⟶ U
  /-- Composition of composable arrows. -/
  c : pullback s t ⟶ R
  /-- The identity-arrow map. -/
  e : U ⟶ R
  /-- The inverse-arrow map. -/
  i : R ⟶ R
  /-- The source of a composite is the source of its earlier arrow. -/
  comp_source : c ≫ s = pullback.snd s t ≫ s
  /-- The target of a composite is the target of its later arrow. -/
  comp_target : c ≫ t = pullback.fst s t ≫ t
  /-- Identity arrows have the specified source. -/
  identity_source : e ≫ s = 𝟙 U
  /-- Identity arrows have the specified target. -/
  identity_target : e ≫ t = 𝟙 U
  /-- Inversion exchanges source with target. -/
  inverse_source : i ≫ s = t
  /-- Inversion exchanges target with source. -/
  inverse_target : i ≫ t = s
  /-- Composition is associative on generalized arrows. -/
  associativity :
    ∀ {W : C ⥤ Type w} (a b d : W ⟶ R)
      (h_ab : a ≫ s = b ≫ t) (h_bd : b ≫ s = d ≫ t)
      (h_ab_d : (pullback.lift a b h_ab ≫ c) ≫ s = d ≫ t)
      (h_a_bd : a ≫ s = (pullback.lift b d h_bd ≫ c) ≫ t),
      pullback.lift (pullback.lift a b h_ab ≫ c) d h_ab_d ≫ c =
        pullback.lift a (pullback.lift b d h_bd ≫ c) h_a_bd ≫ c
  /-- Composing an arrow with the identity at its source does not change it. -/
  right_identity :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : a ≫ s = ((a ≫ s) ≫ e) ≫ t),
      pullback.lift a ((a ≫ s) ≫ e) h ≫ c = a
  /-- Composing the identity at the target of an arrow with that arrow does not change it. -/
  left_identity :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : ((a ≫ t) ≫ e) ≫ s = a ≫ t),
      pullback.lift ((a ≫ t) ≫ e) a h ≫ c = a
  /-- Composing an arrow after its inverse gives the identity at its target. -/
  inverse_comp :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : a ≫ s = (a ≫ i) ≫ t),
      pullback.lift a (a ≫ i) h ≫ c = (a ≫ t) ≫ e
  /-- Composing the inverse of an arrow after it gives the identity at its source. -/
  comp_inverse :
    ∀ {W : C ⥤ Type w} (a : W ⟶ R)
      (h : (a ≫ i) ≫ s = a ≫ t),
      pullback.lift (a ≫ i) a h ≫ c = (a ≫ s) ≫ e

namespace GroupoidInFunctors

variable {C : Type u} [Category.{v} C]

/-- Compose two generalized arrows whose source and target agree. -/
def compose (G : GroupoidInFunctors.{u, v, w} C) {W : C ⥤ Type w} (a b : W ⟶ G.R)
    (h : a ≫ G.s = b ≫ G.t) : W ⟶ G.R :=
  pullback.lift a b h ≫ G.c

/-- Compose two arrows in the evaluation at an object `T`. -/
def composePoints (G : GroupoidInFunctors.{u, v, w} C) (T : C)
    (later earlier : G.R.obj T)
    (h : G.s.app T later = G.t.app T earlier) : G.R.obj T :=
  G.c.app T <|
    (pullbackObjIso G.s G.t T :
        (pullback G.s G.t).obj T ≅ pullback (G.s.app T) (G.t.app T)).inv <|
      (CategoryTheory.Limits.Types.pullbackIsoPullback (G.s.app T) (G.t.app T)).inv
        (⟨(later, earlier), h⟩ : Types.PullbackObj (G.s.app T) (G.t.app T))

/-- A morphism between two objects of the evaluation of a groupoid in functors. -/
structure PointHom (G : GroupoidInFunctors.{u, v, w} C) (T : C) (x y : G.U.obj T) where
  /-- The underlying arrow at `T`. -/
  arrow : G.R.obj T
  /-- The arrow has source `x`. -/
  source : G.s.app T arrow = x
  /-- The arrow has target `y`. -/
  target : G.t.app T arrow = y

namespace PointHom

/-- Construct a pointwise morphism from an arrow with specified endpoints. -/
def ofArrow {G : GroupoidInFunctors.{u, v, w} C} {T : C} {x y : G.U.obj T} (arrow : G.R.obj T)
    (source : G.s.app T arrow = x) (target : G.t.app T arrow = y) :
    G.PointHom T x y :=
  ⟨arrow, source, target⟩

end PointHom

namespace PointHom

end PointHom

/-- The canonical map between composable-arrow pullbacks induced by maps of objects and arrows. -/
def composableMap {G H : GroupoidInFunctors.{u, v, w} C} (obj : G.U ⟶ H.U) (arrow : G.R ⟶ H.R)
    (map_s : G.s ≫ obj = arrow ≫ H.s) (map_t : G.t ≫ obj = arrow ≫ H.t) :
    pullback G.s G.t ⟶ pullback H.s H.t :=
  pullback.map G.s G.t H.s H.t arrow arrow obj map_s map_t

/-- A morphism of groupoids in functors consists of compatible maps on objects and arrows. -/
structure Hom (G H : GroupoidInFunctors.{u, v, w} C) where
  /-- The map on objects. -/
  obj : G.U ⟶ H.U
  /-- The map on arrows. -/
  arrow : G.R ⟶ H.R
  /-- Compatibility with source. -/
  map_s : G.s ≫ obj = arrow ≫ H.s
  /-- Compatibility with target. -/
  map_t : G.t ≫ obj = arrow ≫ H.t
  /-- Compatibility with composition. -/
  map_c : G.c ≫ arrow = composableMap obj arrow map_s map_t ≫ H.c

namespace Hom

/-- The induced map on pullbacks of the source and target maps. -/
def composableMap {G H : GroupoidInFunctors.{u, v, w} C} (f : Hom G H) :
    pullback G.s G.t ⟶ pullback H.s H.t :=
  GroupoidInFunctors.composableMap f.obj f.arrow f.map_s f.map_t

end Hom

end GroupoidInFunctors

end CategoryTheory
