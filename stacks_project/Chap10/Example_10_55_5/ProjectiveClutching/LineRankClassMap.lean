/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Basic

public import stacks_project.Chap10.Example_10_55_5.ProjectiveClutching.LineResidualPicard

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w

section

variable (k : Type u) [Field k]

local notation "R" => Polynomial.equalEndpoint k

/-- Helper for Chap10 Example 10 55 5: subtracting a fixed additive-group element from every
term of a finite sum is undone by adding the cardinal multiple of that fixed element. -/
private theorem finsetSumSubConstAddCardZsmul
    {G : Type*} [AddCommGroup G] {ι : Type*} (s : Finset ι) (f : ι → G) (a : G) :
    s.sum (fun i => f i - a) + (s.card : ℤ) • a = s.sum f := by
  -- Induct over the finite support so the only algebra left at each step is cancellation in an
  -- additive commutative group.
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      simp only [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
      calc
        (f i - a + s.sum (fun j => f j - a)) + ((s.card : ℤ) • a + a) =
            f i + (s.sum (fun j => f j - a) + (s.card : ℤ) • a) := by
              abel
        _ = f i + s.sum f := by
              rw [ih]

end
