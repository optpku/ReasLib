/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Restriction
import all ReasLib.AlgebraicGeometry.FiniteHilbertStack.Restriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The category of finite Hilbert lifts

Objects are quintuples `(U, Z, y, x, α)` with `Z ⟶ U` finite locally free
of the specified rank and `α : y|_Z ≅ F(x)`. Morphisms preserve these data
and give pullback squares on the finite locally free schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}
variable {X Y : GroupoidsOver S}

section

open CategoryTheory.Functor.Fiber

set_option backward.isDefEq.respectTransparency false

-- These equations compare restriction maps after composition with their cartesian lifts.
section
variable {𝒳 : Type (u + 1)} [Category.{u} 𝒳]
variable {p : 𝒳 ⥤ Over S} [p.IsFibered]

@[reassoc] private theorem restrictHom_fac {U Z : Over S} {ξ ξ' : p.Fiber U}
    (φ : ξ ⟶ ξ') (f : Z ⟶ U) :
    (fiberInclusion.map (restrictHom φ f)) ≫ IsPreFibered.pullbackMap ξ'.property f =
      IsPreFibered.pullbackMap ξ.property f ≫ fiberInclusion.map φ := by
  haveI := φ.property
  exact IsCartesian.fac p f (IsPreFibered.pullbackMap ξ'.property f)
    (IsPreFibered.pullbackMap ξ.property f ≫ fiberInclusion.map φ)

@[reassoc] private theorem restrictObj_eq_hom_fac {U Z : Over S} (ξ : p.Fiber U)
    {f g : Z ⟶ U} (h : f = g) :
    (fiberInclusion.map (restrictObj_eq ξ h).hom) ≫ IsPreFibered.pullbackMap ξ.property g =
      IsPreFibered.pullbackMap ξ.property f := by
  subst g
  exact Category.id_comp _

omit [p.IsFibered] in
@[reassoc] private theorem fiberIso_hom_inv_id {U : Over S} {ξ ξ' : p.Fiber U}
    (e : ξ ≅ ξ') :
    fiberInclusion.map e.hom ≫ fiberInclusion.map e.inv = 𝟙 (fiberInclusion.obj ξ) :=
  congrArg Subtype.val e.hom_inv_id

omit [p.IsFibered] in
@[reassoc] private theorem fiberIso_inv_hom_id {U : Over S} {ξ ξ' : p.Fiber U}
    (e : ξ ≅ ξ') :
    fiberInclusion.map e.inv ≫ fiberInclusion.map e.hom = 𝟙 (fiberInclusion.obj ξ') :=
  congrArg Subtype.val e.inv_hom_id

end

variable {F : X ⟶ Y} {d : ℕ}

-- Postcompose with the inverse comparison and the cartesian lift of π'.
-- Its universal property detects equality of arrows lying over g.

end

section

open CategoryTheory.Functor.Fiber

set_option backward.isDefEq.respectTransparency false

-- These equations compare restriction maps after composition with their cartesian lifts.
variable {F : X ⟶ Y} {d : ℕ}

end

end AlgebraicGeometry.FiniteHilbertStack
