/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import ReasLib.CategoryTheory.Fibered.Fiber.Hom
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Infinitesimal automorphisms in a category cofibered in groupoids

For a functor into a base category, this file defines the relative subgroup of fibre
automorphisms fixing a lifted morphism and the induced automorphism homomorphism along a
cocartesian lift.
-/

@[expose] public section

open CategoryTheory

universe uC uS vC vS

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CategoryTheory.Functor

open Fiber

/-- The subgroup of automorphisms of `x'` whose fibre inclusion fixes the morphism `φ`. -/
noncomputable def infinitesimalAut (p : S ⥤ C)
    [IsFibered.InGroupoids p.op] {A' A : C} (f : A' ⟶ A)
    {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ] :
    Subgroup (Aut x') where
  carrier := {α | fiberInclusion.map α.asIso.hom ≫ φ = φ}
  mul_mem' := by
    intro α β hα hβ
    change fiberInclusion.map α.asIso.hom ≫ φ = φ at hα
    change fiberInclusion.map β.asIso.hom ≫ φ = φ at hβ
    change fiberInclusion.map (β.asIso.hom ≫ α.asIso.hom) ≫ φ = φ
    rw [Functor.map_comp, Category.assoc, hα, hβ]
  one_mem' := by
    change fiberInclusion.map (𝟙 x') ≫ φ = φ
    simp
  inv_mem' := by
    intro α hα
    change fiberInclusion.map α.asIso.hom ≫ φ = φ at hα
    change fiberInclusion.map α.asIso.inv ≫ φ = φ
    calc
      fiberInclusion.map α.asIso.inv ≫ φ =
          fiberInclusion.map α.asIso.inv ≫ (fiberInclusion.map α.asIso.hom ≫ φ) :=
        congrArg (fiberInclusion.map α.asIso.inv ≫ ·) hα.symm
      _ = φ := by
        rw [← Category.assoc, ← Functor.map_comp, α.asIso.inv_hom_id, Functor.map_id,
          Category.id_comp]

/-- Membership in `infinitesimalAut` is the equation obtained by composing with `φ`. -/
theorem mem_infinitesimalAut (p : S ⥤ C)
    [IsFibered.InGroupoids p.op] {A' A : C} (f : A' ⟶ A)
    {x' : p.Fiber A'} {x : p.Fiber A}
    (φ : fiberInclusion.obj x' ⟶ fiberInclusion.obj x) [p.IsHomLift f φ]
    (α : Aut x') :
    α ∈ infinitesimalAut p f φ ↔ fiberInclusion.map α.asIso.hom ≫ φ = φ := Iff.rfl

end CategoryTheory.Functor
