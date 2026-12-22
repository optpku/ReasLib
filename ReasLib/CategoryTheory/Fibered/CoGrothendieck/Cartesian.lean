/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Cartesian factor maps in a groupoid-valued co-Grothendieck construction

The canonical lifted object and arrow are Mathlib's reindexing and identity-fibre
arrow. For any other arrow, the factor is the native Cartesian factor followed
by the inverse of its supplied fibre isomorphism.
-/

@[expose] public section

noncomputable section

universe u v uF vF

namespace CategoryTheory.Pseudofunctor.CoGrothendieck

open Opposite _root_.CategoryTheory.Functor
open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF})
variable [∀ U, IsGroupoid (F.obj U)]

/-- An arrow's fibre isomorphism, viewed in the total category over its original base.
Its inverse is the actual inverse in the supplied groupoid fibre. -/
def fiberIso {a b : ∫ᶜ F} (φ : a ⟶ b) :
    a ≅ domainCartesianLift b.fiber φ.base :=
  (ι F a.base).mapIso (asIso φ.fiber)

/-- The actual factor over `g`: first factor through the native Cartesian lift,
then use the inverse of the original arrow's fibre isomorphism. -/
def factorMap {a b a' : ∫ᶜ F} (φ : a ⟶ b) (g : a'.base ⟶ a.base)
    (τ : a' ⟶ b) (hτ : (forget F).IsHomLift (g ≫ φ.base) τ) : a' ⟶ a :=
  letI := hτ
  homCartesianLift φ.base g τ ≫ (fiberIso F φ).inv

end CategoryTheory.Pseudofunctor.CoGrothendieck
