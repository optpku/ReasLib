/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RestrictScalars.Pair
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf

/-!
# Restriction of scalars for algebraic spaces

Given morphisms `X ⟶ Z ⟶ B` of algebraic spaces over a scheme `S`, the
restriction-of-scalars functor `Res_{Z/B}(X)` sends a scheme `T` over `S` to
the set of pairs `(a, b)` with `a : T ⟶ B` and `b : T ×_{a,B} Z ⟶ X` a
morphism over `Z`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

/-- The fibre product `T ×_{a,B} Z` of a morphism `a : T ⟶ B` from a scheme
over `S` with `g : Z ⟶ B`. -/
def fiber {S : Scheme.{u}} {Z B : AlgebraicSpace S} (g : Z ⟶ B) {T : Over S}
    (a : ofOver T ⟶ B) : AlgebraicSpace S :=
  pullback a g

/-- The projection `T ×_{a,B} Z ⟶ T`. -/
def fiberFst {S : Scheme.{u}} {Z B : AlgebraicSpace S} (g : Z ⟶ B) {T : Over S}
    (a : ofOver T ⟶ B) : fiber g a ⟶ ofOver T :=
  pullback.fst a g

/-- The projection `T ×_{a,B} Z ⟶ Z`. -/
def fiberSnd {S : Scheme.{u}} {Z B : AlgebraicSpace S} (g : Z ⟶ B) {T : Over S}
    (a : ofOver T ⟶ B) : fiber g a ⟶ Z :=
  pullback.snd a g

/-- The functor of points of the fibre product `T ×_{a,B} Z`, using the canonical
categorical pullback. -/
def fiberFunctorOfPoints {S : Scheme.{u}} {Z B : AlgebraicSpace S} (g : Z ⟶ B)
    {T : Over S} (a : ofOver T ⟶ B) : (Over S)ᵒᵖ ⥤ Type u :=
  (fiber g a).functorOfPoints

/-- The functor of points of `fiber g a` is the canonical fibre presheaf. -/
theorem fiber_functorOfPoints {S : Scheme.{u}} {Z B : AlgebraicSpace S}
    (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) :
    (fiber g a).functorOfPoints = fiberFunctorOfPoints g a := rfl

/-- The comparison `T' ×_{a',B} Z ⟶ T ×_{a,B} Z` induced by `φ : T' ⟶ T`. -/
def fiberMap {S : Scheme.{u}} {Z B : AlgebraicSpace S} (g : Z ⟶ B) {T T' : Over S}
    (φ : T' ⟶ T) (a : ofOver T ⟶ B) :
    fiber g ((CategoryTheory.yoneda.map φ : ofOver T' ⟶ ofOver T) ≫ a) ⟶ fiber g a :=
  RestrictScalars.fiberMap (S := S) (Z := Z) (B := B)
    (T := ofOver T) (T' := ofOver T') g a
    (CategoryTheory.yoneda.map φ : ofOver T' ⟶ ofOver T)

/-- A pair `(a, b)` consisting of a morphism `a : T ⟶ B` and a morphism
`b : T ×_{a,B} Z ⟶ X` over `Z`. -/
@[deprecated RestrictScalars.Pair (since := "2026-10-22")]
abbrev Pair {S : Scheme.{u}} {X Z B : AlgebraicSpace S} (f : X ⟶ Z)
    (g : Z ⟶ B) (T : Over S) := RestrictScalars.Pair f g (ofOver T)

namespace Pair

/-- Compatibility projection to the canonical pair base morphism. -/
abbrev base {S : Scheme.{u}} {X Z B : AlgebraicSpace S} {f : X ⟶ Z} {g : Z ⟶ B}
    {T : Over S} (p : RestrictScalars.Pair f g (ofOver T)) := p.a

/-- Compatibility projection to the canonical pair lift. -/
abbrev lift {S : Scheme.{u}} {X Z B : AlgebraicSpace S} {f : X ⟶ Z} {g : Z ⟶ B}
    {T : Over S} (p : RestrictScalars.Pair f g (ofOver T)) := p.b

/-- Build a restriction-of-scalars pair from a morphism `a : T ⟶ B`, a morphism
`b : T ×_{a,B} Z ⟶ X`, and the over-`Z` triangle. -/
def of {S : Scheme.{u}} {X Z B : AlgebraicSpace S} {f : X ⟶ Z} {g : Z ⟶ B}
    {T : Over S} (base : ofOver T ⟶ B) (lift : fiber g base ⟶ X)
    (overZ : lift ≫ f = fiberSnd g base) : RestrictScalars.Pair f g (ofOver T) :=
  RestrictScalars.Pair.of base lift overZ

/-- A restriction-of-scalars pair consists of the over-`Z` triangle together with
the pullback cone identity on `T ×_{a,B} Z`. -/
theorem spec {S : Scheme.{u}} {X Z B : AlgebraicSpace S} {f : X ⟶ Z} {g : Z ⟶ B}
    {T : Over S} (p : RestrictScalars.Pair f g (ofOver T)) :
    p.b ≫ f = fiberSnd g p.a ∧
      fiberFst g p.a ≫ p.a = fiberSnd g p.a ≫ g :=
  RestrictScalars.Pair.spec p

/-- Restriction-of-scalars pairs are equivalent to dependent pairs of a base
morphism `a : T ⟶ B` and a lift over `Z`. -/
def sigmaEquiv {S : Scheme.{u}} {X Z B : AlgebraicSpace S} {f : X ⟶ Z}
    {g : Z ⟶ B} {T : Over S} :
    RestrictScalars.Pair f g (ofOver T) ≃
      Σ (a : ofOver T ⟶ B), {b : fiber g a ⟶ X // b ≫ f = fiberSnd g a} where
  toFun p := ⟨p.a, ⟨p.b, (spec (T := T) p).1⟩⟩
  invFun p := of (T := T) p.fst p.snd.val p.snd.property
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

end Pair

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars

/-- The canonical fibre is the categorical pullback. -/
def fiberPullbackIso {S : Scheme.{u}} {Z B : AlgebraicSpace S} (g : Z ⟶ B)
    {T : Over S} (a : ofOver T ⟶ B) : fiber g a ≅ pullback a g :=
  Iso.refl _

/-- The canonical comparison preserves the projection to the test scheme. -/
theorem fiberPullbackIso_hom_fst {S : Scheme.{u}} {Z B : AlgebraicSpace S}
    (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) :
    (fiberPullbackIso g a).hom ≫ pullback.fst a g = fiberFst g a :=
  by exact Category.id_comp _

/-- The canonical comparison preserves the projection to `Z`. -/
theorem fiberPullbackIso_hom_snd {S : Scheme.{u}} {Z B : AlgebraicSpace S}
    (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) :
    (fiberPullbackIso g a).hom ≫ pullback.snd a g = fiberSnd g a :=
  by exact Category.id_comp _

/-- The inverse comparison preserves the projection to the test scheme. -/
theorem fiberPullbackIso_inv_fst {S : Scheme.{u}} {Z B : AlgebraicSpace S}
    (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) :
    (fiberPullbackIso g a).inv ≫ fiberFst g a = pullback.fst a g :=
  by exact Category.id_comp _

/-- The inverse comparison preserves the projection to `Z`. -/
theorem fiberPullbackIso_inv_snd {S : Scheme.{u}} {Z B : AlgebraicSpace S}
    (g : Z ⟶ B) {T : Over S} (a : ofOver T ⟶ B) :
    (fiberPullbackIso g a).inv ≫ fiberSnd g a = pullback.snd a g :=
  by exact Category.id_comp _

end AlgebraicGeometry.AlgebraicSpace.RestrictionOfScalars
