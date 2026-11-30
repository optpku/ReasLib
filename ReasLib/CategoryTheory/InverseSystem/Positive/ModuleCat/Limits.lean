/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import ReasLib.CategoryTheory.InverseSystem.Positive.Limits
public import ReasLib.CategoryTheory.InverseSystem.Positive.ModuleCat
public import ReasLib.CategoryTheory.InverseSystem.OrderDual.ModuleCat.Limits

/-!
# Limits of Positive Module Inverse Systems

This leaf specializes the generic order-dual linear limit compatibility to the positive-natural
successor map.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.PNatInverseSystem

variable {R : Type u} [Ring R]

/-- The linear map underlying the canonical projection from the limit of a positive inverse system
to its stage `n`. -/
abbrev limitProjectionLinearMap (F : PNatInverseSystem (ModuleCat.{v} R)) [HasLimit F]
    (n : ℕ+) :
    (limit F : ModuleCat.{v} R) →ₗ[R] F.stage n :=
  OrderDualInverseSystem.limitProjectionLinearMap F n

/-- The coordinate at `m` of the compatible lift of an element at stage `n`:
project down when `m ≤ n`, and recursively lift through successor maps otherwise. -/
def limitProjectionSectionStage
    (F : PNatInverseSystem (ModuleCat.{v} R))
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) (m : ℕ+) : F.stage m :=
  PNat.recOn m
    (F.transitionLinearMap (one_le : (1 : ℕ+) ≤ n) x)
    (fun k y ↦ if h : k + 1 ≤ n then F.transitionLinearMap h x
      else Function.surjInv (h_step k) y)

private theorem limitProjectionSectionStage_of_le
    (F : PNatInverseSystem (ModuleCat.{v} R))
    (h_step : ∀ n : ℕ+, Function.Surjective (F.stepLinearMap n))
    (n : ℕ+) (x : F.stage n) (m : ℕ+) (hm : m ≤ n) :
    limitProjectionSectionStage F h_step n x m = F.transitionLinearMap hm x := by
  cases m using PNat.recOn with
  | one => rfl
  | succ m => simp only [limitProjectionSectionStage, PNat.recOn_succ, dite_eq_left hm]

end CategoryTheory.PNatInverseSystem
