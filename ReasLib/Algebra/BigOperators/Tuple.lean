/-
Project repository: https://github.com/optpku/ReasLib
Source: https://github.com/qinz1yang/differential-geometry
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite sums and products over tuples
-/

public section

protected theorem Fin.Internal.castAdd_ne_natAdd {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_castAdd, Fin.val_natAdd] at hv
  have := i.isLt
  omega

theorem Matrix.vec_pair_eq_ite {α : Type*} (a b : α) :
    ![a, b] = fun q => if q = 0 then a else b := by
  funext i
  exact Fin.cases rfl (fun j => by rw [Fin.eq_zero j]; rfl) i

theorem Matrix.update_vec_pair_zero {α : Type*} (a b c : α) :
    Function.update ![a, b] (0 : Fin 2) c = ![c, b] := by
  funext i
  by_cases hi : i = 0 <;> simp [Matrix.vec_pair_eq_ite, hi]

namespace Fintype

variable {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [CommMonoid M]

@[to_additive]
theorem prod_fun_unique {ι : Type*} [Fintype ι] [Unique ι] [DecidableEq ι]
    (f : (ι → α) → M) : ∏ x, f x = ∏ a, f (fun _ => a) :=
  ((Equiv.funUnique ι α).symm.prod_comp f).symm

@[to_additive]
theorem prod_fin_cons {n : ℕ} (f : (Fin (n + 1) → α) → M) :
    ∏ x, f x = ∏ i, ∏ y : Fin n → α, f (Fin.cons i y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => α)).prod_comp f, prod_prod_type]
  rfl

@[to_additive]
theorem prod_fin_snoc {n : ℕ} (f : (Fin (n + 1) → α) → M) :
    ∏ x, f x = ∏ y : Fin n → α, ∏ i, f (Fin.snoc y i) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => α)).prod_comp f, prod_prod_type, Finset.prod_comm]
  rfl

@[to_additive]
theorem prod_fin_append {m n : ℕ} (f : (Fin (m + n) → α) → M) :
    ∏ x, f x = ∏ y : Fin m → α, ∏ z : Fin n → α, f (Fin.append y z) := by
  rw [← (Fin.appendEquiv m n).prod_comp f, prod_prod_type]
  rfl

@[to_additive]
theorem prod_fin_two (f : (Fin 2 → α) → M) :
    ∏ x, f x = ∏ i, ∏ j, f ![i, j] := by
  simp_rw [prod_fin_cons]
  simp only [Fintype.prod_unique]
  rfl

@[to_additive]
theorem prod_fin_three (f : (Fin 3 → α) → M) :
    ∏ x, f x = ∏ i, ∏ j, ∏ k, f ![i, j, k] := by
  rw [prod_fin_cons]
  simp_rw [prod_fin_two]
  rfl

@[to_additive]
theorem prod_fin_four (f : (Fin 4 → α) → M) :
    ∏ x, f x = ∏ i, ∏ j, ∏ k, ∏ l, f ![i, j, k, l] := by
  rw [prod_fin_cons]
  simp_rw [prod_fin_cons, Fintype.prod_unique]
  rfl

@[to_additive]
theorem prod_comm_blocks (f : α → β → γ → δ → M) :
    ∏ i, ∏ j, ∏ k, ∏ l, f i j k l = ∏ k, ∏ l, ∏ i, ∏ j, f i j k l := by
  simpa only [prod_prod_type] using
    (Finset.prod_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ij : α × β) (kl : γ × δ) => f ij.1 ij.2 kl.1 kl.2))

protected theorem Internal.sum_three_cycle {A : Type*} [Fintype A]
    {R : Type*} [AddCommMonoid R] (F : A → A → A → R) :
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ b, ∑ c, F b c a := by
  calc
    (∑ a, ∑ b, ∑ c, F a b c) = ∑ a, ∑ c, ∑ b, F a b c :=
      Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

/-- A product supported on tuples that vary in a single coordinate can be
taken over just that coordinate. -/
@[to_additive /-- A sum supported on tuples that vary in a single coordinate can be
taken over just that coordinate. -/]
theorem prod_eq_prod_update [DecidableEq α] (x : α → β) (i : α)
    (f : (α → β) → M) (hf : ∀ y, f y ≠ 1 → ∀ j, j ≠ i → y j = x j) :
    (∏ y, f y) = ∏ a, f (Function.update x i a) := by
  classical
  have hinj : Function.Injective (Function.update x i) := by
    intro a b h
    simpa only [Function.update_self] using congrFun h i
  rw [← Finset.prod_image hinj.injOn]
  symm
  apply Finset.prod_subset (Finset.subset_univ _)
  intro y _ hy
  by_contra h
  refine hy (Finset.mem_image.mpr ⟨y i, Finset.mem_univ _, ?_⟩)
  funext j
  by_cases hj : j = i
  · rw [hj, Function.update_self]
  · rw [Function.update_of_ne hj, hf y h j hj]

/-- A product of Kronecker deltas identifies every coordinate except one. -/
theorem sum_prod_ite_erase_mul [DecidableEq α] [DecidableEq β] {R : Type*} [CommSemiring R]
    (x : α → β) (i : α) (f : (α → β) → R) :
    (∑ y : α → β, (∏ j ∈ Finset.univ.erase i, if x j = y j then (1 : R) else 0) * f y) =
      ∑ a, f (Function.update x i a) := by
  rw [sum_eq_sum_update x i]
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.prod_eq_one, one_mul]
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, ite_eq_left rfl]
  · intro y hy j hj
    by_contra h
    exact hy (by rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      (ite_eq_right (Ne.symm h)), zero_mul])

end Fintype
