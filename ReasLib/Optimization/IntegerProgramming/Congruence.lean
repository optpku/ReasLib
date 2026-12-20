/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite residue states for rational congruences

A nonnegative integer assignment determines a vector of fractional row sums
at each prefix of the variables. Reducing each variable modulo the product
of the data denominators preserves these residues and gives a finite set of
states at each stage. Choosing the next variable updates the state by adding
one column contribution and taking fractional parts. Terminal feasibility
requires the final residue to match the fractional part of the right-hand side.
-/

@[expose] public section

open scoped BigOperators

namespace RationalCongruence

noncomputable section

variable {m n : ℕ}

/-- The row-sum residue vector obtained from the first `t` variables of the nonnegative integer
assignment `x`. -/
def partialResidue
    (a : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin (n + 1))
    (x : Fin n → ℕ) : Fin m → ℚ :=
  fun i ↦
    Int.fract
      (Finset.sum (Finset.univ.filter fun j : Fin n ↦ j.1 < t.1) fun j ↦ a i j * (x j : ℚ))

/-- A common modulus for rational congruence data, given by multiplying all
right-hand-side denominators and all matrix-entry denominators. -/
def modulus
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℕ :=
  (∏ i, (b i).den) * ∏ i, ∏ j, (a i j).den

/-- Assignments choosing a bounded residue representative modulo the common data modulus
for each variable. -/
abbrev BoundedAssignment
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :=
  Fin n → Fin (modulus a b)

/-- The finite stage-`t` state space obtained by restricting each variable to a bounded
representative modulo the common data modulus. -/
def states
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (t : Fin (n + 1)) : Finset (Fin m → ℚ) :=
  Finset.univ.image fun x : BoundedAssignment a b ↦
    partialResidue a t (fun j ↦ (x j : ℕ))

/-- The zero residue vector belongs to the initial stage-state space. -/
theorem zero_mem_states
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    (fun _ : Fin m ↦ (0 : ℚ)) ∈ states a b 0 := by
  classical
  have hmod : 0 < modulus a b := by
    unfold modulus
    positivity
  let x : BoundedAssignment a b := fun _ ↦ ⟨0, hmod⟩
  refine Finset.mem_image.mpr ?_
  refine ⟨x, by simp [x], ?_⟩
  ext i
  simp [x, partialResidue]

/-- The common modulus is positive because it is a product of positive
rational denominators. -/
theorem modulus_pos
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    0 < modulus a b := by
  -- Every denominator is positive, so the defining product is positive as well.
  unfold modulus
  positivity

/-- Each matrix-entry denominator divides the common modulus. -/
theorem den_dvd_modulus
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (j : Fin n) :
    (a i j).den ∣ modulus a b := by
  -- The entry denominator appears as a factor in the matrix-denominator product.
  unfold modulus
  have h_inner : (a i j).den ∣ ∏ j' : Fin n, (a i j').den := by
    exact Finset.dvd_prod_of_mem (fun j' : Fin n ↦ (a i j').den)
      (by simp : j ∈ (Finset.univ : Finset (Fin n)))
  have h_outer : (∏ j' : Fin n, (a i j').den) ∣ ∏ i' : Fin m, ∏ j' : Fin n, (a i' j').den := by
    exact Finset.dvd_prod_of_mem (fun i' : Fin m ↦ ∏ j' : Fin n, (a i' j').den)
      (by simp : i ∈ (Finset.univ : Finset (Fin m)))
  exact dvd_trans (dvd_trans h_inner h_outer) (dvd_mul_left _ _)

/-- Multiplying any matrix entry by the common modulus produces an
integer. -/
theorem exists_int_mul_modulus
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (i : Fin m)
    (j : Fin n) :
    ∃ z : ℤ, a i j * (modulus a b : ℚ) = z := by
  rcases den_dvd_modulus a b i j with ⟨k, hk⟩
  -- Clear the denominator by factoring the common modulus through `(a i j).den`.
  refine ⟨(a i j).num * k, ?_⟩
  calc
    a i j * (modulus a b : ℚ)
        = a i j * (((a i j).den * k : ℕ) : ℚ) := by rw [hk]
    _ = (a i j * (a i j).den) * k := by rw [Nat.cast_mul, mul_assoc]
    _ = ((a i j).num : ℚ) * k := by rw [Rat.mul_den_eq_num]
    _ = ((a i j).num * k : ℤ) := by norm_num

/-- Reducing each variable modulo the common modulus leaves every stage
residue unchanged. -/
theorem partialResidue_mod_modulus
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (t : Fin (n + 1))
    (x : Fin n → ℕ) :
    partialResidue a t x =
      partialResidue a t
        (fun j ↦ x j % modulus a b) := by
  let M := modulus a b
  ext i
  let s := Finset.univ.filter (fun j : Fin n ↦ j.1 < t.1)
  classical
  let z : Fin n → ℤ := fun j ↦
    Classical.choose (exists_int_mul_modulus a b i j) *
      ((x j / M : ℕ) : ℤ)
  have hz :
      ∀ j : Fin n,
        a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ) = z j := by
    intro j
    change a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ) =
      ((Classical.choose (exists_int_mul_modulus a b i j) * ((x j / M : ℕ) : ℤ) : ℤ) : ℚ)
    have hzij := Classical.choose_spec (exists_int_mul_modulus a b i j)
    rw [Int.cast_mul, Int.cast_natCast]
    exact congrArg (fun q : ℚ => q * ((x j / M : ℕ) : ℚ)) hzij
  have hsplit :
      Finset.sum s (fun j ↦ a i j * (x j : ℚ)) =
        Finset.sum s (fun j ↦ a i j * ((x j % M : ℕ) : ℚ)) +
          Finset.sum s (fun j ↦ a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ)) := by
    -- Split each variable into its residue modulo `M` plus a multiple of `M`.
    calc
      Finset.sum s (fun j ↦ a i j * (x j : ℚ)) =
          Finset.sum s
            (fun j ↦
              a i j * ((x j % M : ℕ) : ℚ) +
                a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hxj :
            (x j : ℚ) = ((x j % M + M * (x j / M) : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mod_add_div (x j) M).symm
        calc
          a i j * (x j : ℚ) = a i j * (((x j % M + M * (x j / M) : ℕ) : ℚ)) := by rw [hxj]
          _ =
              a i j * ((x j % M : ℕ) : ℚ) +
                a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ) := by
            norm_num [Nat.cast_add, Nat.cast_mul]
            ring
      _ =
          Finset.sum s (fun j ↦ a i j * ((x j % M : ℕ) : ℚ)) +
            Finset.sum s (fun j ↦ a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ)) := by
        rw [Finset.sum_add_distrib]
  have hfract :
      Int.fract (Finset.sum s (fun j ↦ a i j * (x j : ℚ))) =
        Int.fract (Finset.sum s (fun j ↦ a i j * ((x j % M : ℕ) : ℚ))) := by
    -- The difference between the two sums is an integer-valued correction term.
    refine (Int.fract_eq_fract).2 ?_
    refine ⟨Finset.sum s z, ?_⟩
    calc
      Finset.sum s (fun j ↦ a i j * (x j : ℚ)) -
          Finset.sum s (fun j ↦ a i j * ((x j % M : ℕ) : ℚ)) =
          (Finset.sum s (fun j ↦ a i j * ((x j % M : ℕ) : ℚ)) +
              Finset.sum s (fun j ↦ a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ))) -
            Finset.sum s (fun j ↦ a i j * ((x j % M : ℕ) : ℚ)) := by
        rw [hsplit]
      _ =
          Finset.sum s (fun j ↦ a i j * (M : ℚ) * ((x j / M : ℕ) : ℚ)) := by
        ring
      _ = Finset.sum s (fun j ↦ ((z j : ℤ) : ℚ)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact hz j
      _ = ((Finset.sum s z : ℤ) : ℚ) := by
        simp
  simpa [partialResidue, s] using hfract

/-- The stage residue of every bounded assignment is one of the explicit
finite states. -/
theorem partialResidue_mem_states_of_bounded
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (t : Fin (n + 1))
    (x : BoundedAssignment a b) :
    partialResidue a t (fun j ↦ (x j : ℕ)) ∈
      states a b t := by
  classical
  -- Package the bounded assignment itself as the witness for the image definition.
  refine Finset.mem_image.mpr ?_
  exact ⟨x, by simp, rfl⟩

/-- The final modulo-one row-sum vector of every nonnegative integer assignment lies in the
explicit finite set `states a b (Fin.last n)`. Thus only finitely many such vectors occur. -/
theorem finalResidue_mem_states
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : Fin n → ℕ) :
    partialResidue a (Fin.last n) x ∈
      states a b (Fin.last n) := by
  classical
  let M := modulus a b
  have hM : 0 < M := modulus_pos a b
  let xmod : BoundedAssignment a b :=
    fun j ↦ ⟨x j % M, Nat.mod_lt _ hM⟩
  -- Replace `x` by its bounded representatives modulo the common modulus.
  have hres :
      partialResidue a (Fin.last n) x =
        partialResidue a (Fin.last n) (fun j ↦ (xmod j : ℕ)) := by
    simpa [xmod, M] using
      partialResidue_mod_modulus a b (Fin.last n) x
  rw [hres]
  -- The reduced assignment is itself one of the finite witnesses defining the state space.
  exact partialResidue_mem_states_of_bounded a b (Fin.last n) xmod

/-- The componentwise right-hand-side residue vector `b mod 1`. -/
def rhsResidue (b : Fin m → ℚ) : Fin m → ℚ :=
  fun i ↦ Int.fract (b i)

/-- A nonnegative integer assignment is feasible when its row sums agree with `b` modulo one. -/
def IsFeasible
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : Fin n → ℕ) : Prop :=
  partialResidue a (Fin.last n) x = rhsResidue b

/-- The linear objective value `∑_{j ∈ N} c_j x_j` of a nonnegative integer assignment. -/
def objective
    (c : Fin n → ℚ)
    (x : Fin n → ℕ) : ℝ :=
  ∑ j, (c j : ℝ) * (x j : ℝ)

/-- A bounded representative assignment is feasible when its row sums agree with `b` modulo one. -/
def IsBoundedFeasible
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b) : Prop :=
  IsFeasible a b (fun j ↦ (x j : ℕ))

/-- The linear objective evaluated on the natural values of a bounded representative assignment. -/
def boundedObjective
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (c : Fin n → ℚ)
    (x : BoundedAssignment a b) : ℝ :=
  objective c (fun j ↦ (x j : ℕ))

/-- Updating a residue vector by choosing the value `u` for the variable indexed by `j`. -/
def stepResidue
    (a : Matrix (Fin m) (Fin n) ℚ)
    (j : Fin n)
    (r : Fin m → ℚ)
    (u : ℕ) : Fin m → ℚ :=
  fun i ↦ Int.fract (r i + a i j * (u : ℚ))

/-- The stage-`j + 1` partial residue is obtained from the stage-`j` residue by adding the
contribution of the variable indexed by `j` and taking fractional parts. -/
theorem partialResidue_succ
    (a : Matrix (Fin m) (Fin n) ℚ)
    (j : Fin n)
    (x : Fin n → ℕ) :
    partialResidue a j.succ x =
      stepResidue a j
        (partialResidue a j.castSucc x) (x j) := by
  ext i
  have hcastSucc :
      Finset.univ.filter (fun k : Fin n ↦ k.1 < j.castSucc.1) = Finset.Iio j := by
    ext k
    simp [Finset.mem_Iio]
  have hsucc :
      Finset.univ.filter (fun k : Fin n ↦ k.1 < j.succ.1) = Finset.Iic j := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.val_succ,
      Fin.le_iff_val_le_val, Nat.lt_succ_iff]
  rw [partialResidue, hsucc, stepResidue]
  conv_rhs =>
    rw [partialResidue, hcastSucc]
  rw [← Finset.Iio_insert j, Finset.sum_insert Finset.notMem_Iio_self, add_comm]
  refine (Int.fract_eq_fract).2 ?_
  refine ⟨Int.floor (Finset.sum (Finset.Iio j) fun k ↦ a i k * (x k : ℚ)), ?_⟩
  calc
    ((Finset.sum (Finset.Iio j) fun k ↦ a i k * (x k : ℚ)) + a i j * (x j : ℚ)) -
          (Int.fract (Finset.sum (Finset.Iio j) fun k ↦ a i k * (x k : ℚ)) +
            a i j * (x j : ℚ)) =
        (Finset.sum (Finset.Iio j) fun k ↦ a i k * (x k : ℚ)) -
          Int.fract (Finset.sum (Finset.Iio j) fun k ↦ a i k * (x k : ℚ)) := by
      ring
    _ = Int.floor (Finset.sum (Finset.Iio j) fun k ↦ a i k * (x k : ℚ)) := by simp

/-- If `r` is a stage-`j` residue state and `u` is a bounded representative for the next
variable, then the updated residue vector is a stage-`j + 1` state. -/
theorem stepResidue_mem_states
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (j : Fin n)
    (r : states a b j.castSucc)
    (u : Fin (modulus a b)) :
    stepResidue a j r u ∈
      states a b j.succ := by
  classical
  rcases r with ⟨r, hr⟩
  rcases Finset.mem_image.mp (show r ∈ Finset.univ.image
      (fun x : BoundedAssignment a b ↦
        partialResidue a j.castSucc (fun k ↦ (x k : ℕ))) from hr) with
    ⟨x, -, hx⟩
  refine Finset.mem_image.mpr ?_
  refine ⟨Function.update x j u, by simp, ?_⟩
  rw [partialResidue_succ]
  have hupdate :
      partialResidue a j.castSucc
          (fun k ↦ ((Function.update x j u) k : ℕ)) =
        partialResidue a j.castSucc (fun k ↦ (x k : ℕ)) := by
    ext i
    have hcastSucc :
        Finset.univ.filter (fun k : Fin n ↦ k.1 < j.castSucc.1) = Finset.Iio j := by
      ext k
      simp [Finset.mem_Iio]
    rw [partialResidue, partialResidue, hcastSucc]
    refine congrArg Int.fract ?_
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk_ne : k ≠ j := ne_of_lt (Finset.mem_Iio.mp hk)
    by_cases hkj : k = j
    · exact (hk_ne hkj).elim
    · simp [Function.update, hkj]
  rw [hupdate, hx]
  simp

/-- The terminal stage states whose residue vector already equals the right-hand side `b mod 1`. -/
def terminalStates
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    Finset (states a b (Fin.last n)) :=
  (states a b (Fin.last n)).attach.filter fun r ↦
    r = rhsResidue b

/-- Membership in the terminal-state finset is exactly equality with the
right-hand-side residue vector. -/
theorem mem_terminalStates_iff
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (r : states a b (Fin.last n)) :
    r ∈ terminalStates a b ↔
      (r : Fin m → ℚ) = rhsResidue b := by
  -- The terminal states are precisely the attached final-stage states satisfying this equality.
  simp [terminalStates]

/-- The partial residue at stage `0` is always the zero vector. -/
theorem partialResidue_zero
    (a : Matrix (Fin m) (Fin n) ℚ)
    (x : BoundedAssignment a b) :
    partialResidue a 0 (fun j ↦ (x j : ℕ)) = fun _ : Fin m ↦ (0 : ℚ) := by
  -- The stage-`0` filter is empty, so each row sum is zero before taking the fractional part.
  ext i
  simp [partialResidue]

/-- The stage-`t` partial residue depends only on coordinates whose
index is strictly smaller than `t`. -/
theorem partialResidue_eq_of_eqOn_prefix
    (a : Matrix (Fin m) (Fin n) ℚ)
    (t : Fin (n + 1))
    (x y : Fin n → ℕ)
    (hxy : ∀ j : Fin n, j.1 < t.1 → x j = y j) :
    partialResidue a t x =
      partialResidue a t y := by
  -- Compare the filtered row sums term-by-term on the prefix that stage `t` can see.
  ext i
  unfold partialResidue
  refine congrArg Int.fract ?_
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [hxy j]
  simpa using (Finset.mem_filter.mp hj).2

/-- Changing the current stage variable leaves the preceding partial
residue unchanged. -/
theorem partialResidue_castSucc_update
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (j : Fin n)
    (x : BoundedAssignment a b)
    (u : Fin (modulus a b)) :
    partialResidue a j.castSucc (fun k ↦ ((Function.update x j u) k : ℕ)) =
      partialResidue a j.castSucc (fun k ↦ (x k : ℕ)) := by
  -- Stage `j.castSucc` only sums indices strictly smaller than `j`, so updating `j` itself is
  -- invisible to that partial residue.
  ext i
  have hcastSucc :
      Finset.univ.filter (fun k : Fin n ↦ k.1 < j.castSucc.1) = Finset.Iio j := by
    ext k
    simp [Finset.mem_Iio]
  rw [partialResidue, partialResidue, hcastSucc]
  refine congrArg Int.fract ?_
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk_ne : k ≠ j := ne_of_lt (Finset.mem_Iio.mp hk)
  simp [Function.update, hk_ne]

/-- Updating coordinate `j` changes the next-stage residue exactly by the
step-residue formula. -/
theorem partialResidue_succ_update
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (j : Fin n)
    (u : Fin (modulus a b)) :
    partialResidue a j.succ (fun k ↦ ((Function.update x j u) k : ℕ)) =
      stepResidue a j
        (partialResidue a j.castSucc (fun k ↦ (x k : ℕ))) u := by
  -- Express the updated next-stage residue using the step formula.
  calc
    partialResidue a j.succ (fun k ↦ ((Function.update x j u) k : ℕ)) =
        stepResidue a j
          (partialResidue a j.castSucc
            (fun k ↦ ((Function.update x j u) k : ℕ)))
          ((Function.update x j u) j) := by
      simpa using
        partialResidue_succ a j (fun k ↦ ((Function.update x j u) k : ℕ))
    _ =
        stepResidue a j
          (partialResidue a j.castSucc (fun k ↦ (x k : ℕ))) u := by
      rw [partialResidue_castSucc_update a b j x u]
      simp [Function.update]

/-- Feasibility says the canonical final-stage state belongs to the
terminal-state filter. -/
theorem terminalState_mem
    (a : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (x : BoundedAssignment a b)
    (hx : IsBoundedFeasible a b x) :
    ⟨partialResidue a (Fin.last n) (fun j ↦ (x j : ℕ)),
      partialResidue_mem_states_of_bounded a b (Fin.last n) x⟩ ∈
      terminalStates a b := by
  -- Read terminal-state membership through the cleaned equality interface.
  rw [mem_terminalStates_iff]
  simpa [IsBoundedFeasible, IsFeasible] using hx

end

end RationalCongruence
