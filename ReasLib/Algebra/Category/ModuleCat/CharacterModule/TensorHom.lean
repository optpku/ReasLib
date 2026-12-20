/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Linear.Yoneda
public import ReasLib.Algebra.Category.ModuleCat.CharacterModule.Functor

@[expose] public section

/-!
# Tensor–Hom duality for character modules

Character duality carries a tensor product to the module of linear maps into a
character module, naturally in both module variables.
-/

open CategoryTheory
open scoped MonoidalCategory

universe u

namespace CharacterModule.TensorHom

variable (R : Type u) [CommRing R]

/-- Character currying as a linear equivalence at `X`. -/
noncomputable def appEquiv
    (X : (ModuleCat.{u} R × ModuleCat.{u} R)ᵒᵖ) :
    CharacterModule (TensorProduct R X.unop.1 X.unop.2) ≃ₗ[R]
      (X.unop.1 ⟶ CharacterModule.moduleObj R X.unop.2) :=
  (CharacterModule.homEquiv
    (R := R) (A := X.unop.1) (B := X.unop.2)).symm.trans
    (ModuleCat.homLinearEquiv :
      (X.unop.1 ⟶ CharacterModule.moduleObj R X.unop.2) ≃ₗ[R]
        (X.unop.1 →ₗ[R] CharacterModule X.unop.2)).symm

end CharacterModule.TensorHom
