/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Choice.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Coherence

/-!
# Choice-specialized reindexing core

This leaf exposes the selected reindexing functors, their cartesian arrows,
and their universal factorization API. The choice-free `Cleavage` API remains
the canonical owner; `Functor.Chosen` makes the selected cleavage explicit.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open _root_.CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor

/-- The standard-fiber object selected by reindexing along `f` for the chosen cleavage. -/
noncomputable def Chosen.reindexObj (p : S ⥤ C) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) : p.Fiber V :=
  (Cleavage.ofIsFibered p).reindexObj f x

/-- The selected strongly cartesian arrow underlying `Chosen.reindex`. -/
noncomputable def Chosen.cartesianHom (p : S ⥤ C) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    (Chosen.reindexObj p f x).1 ⟶ x.1 :=
  (Cleavage.ofIsFibered p).cartesianHom f x

/-- The selected arrow underlying `Chosen.reindex` is strongly cartesian over its base
arrow. -/
instance Chosen.cartesianHom.isStronglyCartesian (p : S ⥤ C) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    p.IsStronglyCartesian f (Chosen.cartesianHom p f x) := by
  exact (Cleavage.reindexLift (Cleavage.ofIsFibered p) f x).isStronglyCartesian

/-- The selected cartesian arrow is a lift of its displayed base arrow. -/
theorem Chosen.cartesianHom.isHomLift (p : S ⥤ C) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    p.IsHomLift f (Chosen.cartesianHom p f x) := by
  exact (Chosen.cartesianHom.isStronglyCartesian p f x).toIsHomLift

/-- The image in the base of the selected cartesian arrow is its displayed base arrow, up to the
endpoint transports carried by the standard-fiber objects. -/
@[simp]
theorem Chosen.cartesianHom.map (p : S ⥤ C) [p.IsFibered]
    {U V : C} (f : V ⟶ U) (x : p.Fiber U) :
    p.map (Chosen.cartesianHom p f x) =
      eqToHom (Chosen.reindexObj p f x).2 ≫ f ≫ eqToHom x.2.symm := by
  exact IsHomLift.fac' p f (Chosen.cartesianHom p f x)

/-- The canonical factor of an ambient morphism through the cartesian arrow selected from a
fibred projection. -/
noncomputable def Chosen.cartesianFactor (p : S ⥤ C) [p.IsFibered]
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U)
    {y : S} (φ : y ⟶ x.1) [p.IsHomLift (g ≫ f) φ] :
    y ⟶ (Chosen.reindexObj p f x).1 :=
  (Cleavage.ofIsFibered p).cartesianFactor f g x φ

/-- The canonical selected factor lies over the remaining base arrow. -/
instance Chosen.cartesianFactor.isHomLift (p : S ⥤ C) [p.IsFibered]
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U)
    {y : S} (φ : y ⟶ x.1) [p.IsHomLift (g ≫ f) φ] :
    p.IsHomLift g (Chosen.cartesianFactor p f g x φ) := by
  exact IsStronglyCartesian.map_isHomLift p f (Chosen.cartesianHom p f x) rfl φ

/-- The canonical selected factor has the prescribed composite with the selected cartesian
arrow. -/
@[simp, reassoc]
theorem Chosen.cartesianFactor.fac (p : S ⥤ C) [p.IsFibered]
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U)
    {y : S} (φ : y ⟶ x.1) [p.IsHomLift (g ≫ f) φ] :
    Chosen.cartesianFactor p f g x φ ≫ Chosen.cartesianHom p f x = φ := by
  exact IsStronglyCartesian.fac p f (Chosen.cartesianHom p f x) rfl φ

/-- A selected factor with the correct base arrow and composite is the canonical one. -/
theorem Chosen.cartesianFactor.unique (p : S ⥤ C) [p.IsFibered]
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U)
    {y : S} (φ : y ⟶ x.1) [p.IsHomLift (g ≫ f) φ]
    (ψ : y ⟶ (Chosen.reindexObj p f x).1) [p.IsHomLift g ψ]
    (hψ : ψ ≫ Chosen.cartesianHom p f x = φ) :
    ψ = Chosen.cartesianFactor p f g x φ := by
  exact IsStronglyCartesian.map_uniq p f (Chosen.cartesianHom p f x) rfl φ ψ hψ

/-- The selected cartesian arrow is right-cancellative among ambient arrows over the same base
arrow. -/
theorem Chosen.cartesianHom.ambient_ext (p : S ⥤ C) [p.IsFibered]
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U)
    {y : S} {φ ψ : y ⟶ (Chosen.reindexObj p f x).1}
    [p.IsHomLift g φ] [p.IsHomLift g ψ]
    (h : φ ≫ Chosen.cartesianHom p f x = ψ ≫ Chosen.cartesianHom p f x) :
    φ = ψ := by
  exact IsStronglyCartesian.ext p f (Chosen.cartesianHom p f x) g h

/-- Universal-property form of `Chosen.cartesianFactor`. -/
theorem Chosen.cartesianFactor.existsUnique (p : S ⥤ C) [p.IsFibered]
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : p.Fiber U)
    {y : S} (φ : y ⟶ x.1) [p.IsHomLift (g ≫ f) φ] :
    ∃! ψ : y ⟶ (Chosen.reindexObj p f x).1,
      p.IsHomLift g ψ ∧ ψ ≫ Chosen.cartesianHom p f x = φ := by
  exact IsStronglyCartesian.universal_property p f (Chosen.cartesianHom p f x)
    g (g ≫ f) rfl φ

/-- The selected reindexing target associated to an ambient morphism: reindex its codomain
along its image in the base. -/
@[stacks 02XN]
noncomputable def Chosen.verticalTarget (p : S ⥤ C) [p.IsFibered]
    {x y : S} (φ : x ⟶ y) : p.Fiber (p.obj x) :=
  (Cleavage.ofIsFibered p).reindexTarget φ

/-- The ambient vertical factor of a morphism through the selected cartesian arrow over its
image in the base. -/
noncomputable def Chosen.verticalFactorHom (p : S ⥤ C) [p.IsFibered]
    {x y : S} (φ : x ⟶ y) : x ⟶ (Chosen.verticalTarget p φ).1 :=
  (Cleavage.ofIsFibered p).verticalFactorHom φ

/-- The selected ambient factor lies over the identity of the source base object. -/
instance Chosen.verticalFactorHom.isHomLift (p : S ⥤ C) [p.IsFibered]
    {x y : S} (φ : x ⟶ y) :
    p.IsHomLift (𝟙 (p.obj x)) (Chosen.verticalFactorHom p φ) := by
  exact @Chosen.cartesianFactor.isHomLift C _ S _ p _
    (p.obj y) (p.obj x) (p.obj x) (p.map φ) (𝟙 (p.obj x))
    (Fiber.mk (p := p) (a := y) rfl) x φ
    (IsHomLift.lift_id_comp p (p.map φ) φ)

end Functor

end CategoryTheory
