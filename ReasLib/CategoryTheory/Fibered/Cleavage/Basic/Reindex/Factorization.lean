/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Lift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Factorization through chosen cartesian arrows

This leaf owns the universal factor through a cleavage's chosen cartesian arrow and its
specialization to the vertical-cartesian factorization of an arbitrary total-category morphism.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

open _root_.CategoryTheory.Functor Fiber

namespace Functor.Cleavage

variable {p : S ⥤ C}

/-- The canonical factor of an ambient morphism through the cartesian arrow selected by a
cleavage. The input morphism lies over `g ≫ f`, and the factor lies over `g`. -/
noncomputable def cartesianFactor (chi : p.Cleavage)
    {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (x : Fiber p U)
    {y : S} (phi : y ⟶ x.1) [p.IsHomLift (g ≫ f) phi] :
    y ⟶ (chi.reindexObj f x).1 :=
  @IsStronglyCartesian.map C S _ _ p V U (chi.reindexObj f x).1 x.1
    f (chi.cartesianHom f x) (chi.reindexLift f x).isStronglyCartesian
    W y g (g ≫ f) rfl phi inferInstance

/-- The reindexing target attached to an ambient morphism: the codomain is reindexed along
its image in the base. This is the data owner for vertical-cartesian factorizations. -/
@[stacks 02XN]
def reindexTarget (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) : Fiber p (p.obj x) :=
  chi.reindexObj (p.map phi)
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y))

/-- The ambient vertical factor of a morphism through the cartesian arrow selected by a
cleavage. -/
noncomputable def verticalFactorHom (chi : p.Cleavage) {x y : S} (phi : x ⟶ y) :
    x ⟶ (chi.reindexTarget phi).1 :=
  @cartesianFactor C _ S _ p chi (p.obj y) (p.obj x) (p.obj x)
    (p.map phi) (𝟙 (p.obj x))
    (Fiber.mk (p := p) (a := y) rfl : Fiber p (p.obj y)) x phi
    (IsHomLift.lift_id_comp p (p.map phi) phi)

end Functor.Cleavage

end CategoryTheory
