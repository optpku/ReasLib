/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Fin.Basic

/-!
# Periodic extension of finite vectors

For a positive length `n`, `Fin.periodicIndex` reduces an integer index modulo `n`.
It fixes indices in the original range, respects subtraction of finite indices, and
is invariant under adding a full period. `Function.periodicExtension` uses this
reduction to extend a vector on `Fin n` to an integer-indexed sequence of period
`n` that agrees with the vector on its original range.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

universe u

namespace Fin

/-- Reduce an integer index modulo a positive period to obtain a `Fin n` index. -/
@[expose] def periodicIndex (n : ℕ) (h : 0 < n) (k : ℤ) : Fin n :=
  @Fin.ofNat n ⟨Nat.ne_of_gt h⟩ (Int.toNat (k % n))

/-- The reduced-value formula for `Fin.periodicIndex`. -/
theorem periodicIndex_val (n : ℕ) (h : 0 < n) (k : ℤ) :
    ((periodicIndex n h k : Fin n) : ℕ) = Int.toNat (k % n) := by
  have hlt : Int.toNat (k % n) < n := by
    rw [Int.toNat_lt_of_ne_zero (Nat.ne_of_gt h)]
    exact Int.emod_lt_of_pos _ (Int.ofNat_lt.mpr h)
  -- Rewrite the `Fin.ofNat` constructor to its canonical natural representative.
  calc
    ((periodicIndex n h k : Fin n) : ℕ) = Int.toNat (k % n) % n := by
      simp [periodicIndex]
    _ = Int.toNat (k % n) := Nat.mod_eq_of_lt hlt

/-- Reducing an index already in the base `Fin n` window leaves it unchanged. -/
theorem periodicIndex_natCast {n : ℕ} (h : 0 < n) (i : Fin n) :
    periodicIndex n h ((i : ℕ) : ℤ) = i := by
  apply Fin.ext
  -- Compare both `Fin` values through the explicit residue formula.
  rw [periodicIndex_val]
  have hmod : (((i : ℕ) : ℤ) % n) = i := by
    exact Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr i.isLt)
  simpa using congrArg Int.toNat hmod

/-- Reducing the signed difference of two indices modulo a positive period gives their
subtraction in `Fin n`. -/
theorem periodicIndex_natCast_sub_natCast {n : ℕ} (h : 0 < n) (i k : Fin n) :
    periodicIndex n h (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) = i - k := by
  -- Compare both reduced indices through their residue representatives in `ℤ`.
  apply Fin.ext
  have hsub : ((i - k : Fin n) : ℤ) = ((i : ℤ) - (k : ℤ)) % n :=
    Fin.coe_int_sub_eq_mod i k
  simpa [periodicIndex_val] using congrArg Int.toNat hsub.symm

/-- Adding one full period does not change the reduced `Fin` index. -/
theorem periodicIndex_add_period {n : ℕ} (h : 0 < n) (k : ℤ) :
    periodicIndex n h (k + n) = periodicIndex n h k := by
  apply Fin.ext
  -- Compare the two reduced indices through their explicit natural-value formula.
  rw [periodicIndex_val, periodicIndex_val]
  simp [Int.add_emod_right]

/-- Reduce an integer index modulo a nonzero period to obtain a `Fin n` index. -/
abbrev periodicIndexOfNeZero {n : ℕ} [NeZero n] (k : ℤ) : Fin n :=
  periodicIndex n n.pos_of_neZero k

/-- The reduced-value formula for `Fin.periodicIndexOfNeZero`. -/
theorem periodicIndexOfNeZero_val {n : ℕ} [NeZero n] (k : ℤ) :
    ((periodicIndexOfNeZero k : Fin n) : ℕ) = Int.toNat (k % n) := by
  simpa [periodicIndexOfNeZero] using periodicIndex_val n n.pos_of_neZero k

/-- Reducing an index already in the base `Fin n` window leaves it unchanged. -/
theorem periodicIndexOfNeZero_natCast {n : ℕ} [NeZero n] (i : Fin n) :
    periodicIndexOfNeZero ((i : ℕ) : ℤ) = i := by
  simpa [periodicIndexOfNeZero] using periodicIndex_natCast n.pos_of_neZero i

end Fin

namespace Function

variable {α : Type u}

/-- Extend a finite vector to an integer-indexed periodic sequence by reducing indices modulo
its length. -/
@[expose] def periodicExtension {n : ℕ} (h : 0 < n) (t : Fin n → α) : ℤ → α :=
  fun i ↦ t (Fin.periodicIndex n h i)

/-- The defining reduced-index formula for `Function.periodicExtension`. -/
theorem periodicExtension_apply {n : ℕ} (h : 0 < n) (t : Fin n → α) (i : ℤ) :
    periodicExtension h t i = t (Fin.periodicIndex n h i) := by
  -- Unfold the extension owner to expose the reduced index.
  simp [periodicExtension]

/-- The periodic extension agrees with the original vector on the base `Fin n` window. -/
theorem periodicExtension_apply_natCast {n : ℕ} (h : 0 < n) (t : Fin n → α) (i : Fin n) :
    periodicExtension h t ((i : ℕ) : ℤ) = t i := by
  simp [periodicExtension, Fin.periodicIndex_natCast h i]

/-- The periodic extension is periodic with period `n`. -/
theorem periodicExtension_isPeriodic {n : ℕ} (h : 0 < n) (t : Fin n → α) :
    Function.Periodic (periodicExtension h t) (n : ℤ) := by
  intro i
  -- A full-period shift leaves the reduced `Fin` index unchanged.
  simp [periodicExtension, Fin.periodicIndex_add_period h i]

/-- The `[NeZero n]` entry point for `Function.periodicExtension`, hiding the
positivity witness. -/
abbrev periodicExtensionOfNeZero {n : ℕ} [NeZero n] (t : Fin n → α) : ℤ → α :=
  periodicExtension n.pos_of_neZero t

/-- The reduced-index formula for `Function.periodicExtensionOfNeZero`. -/
theorem periodicExtensionOfNeZero_apply {n : ℕ} [NeZero n] (t : Fin n → α) (i : ℤ) :
    periodicExtensionOfNeZero t i = t (Fin.periodicIndexOfNeZero i) := by
  simpa [periodicExtensionOfNeZero] using periodicExtension_apply n.pos_of_neZero t i

/-- The `[NeZero n]` periodic extension agrees with the original vector on the base window. -/
theorem periodicExtensionOfNeZero_apply_natCast {n : ℕ} [NeZero n]
    (t : Fin n → α) (i : Fin n) : periodicExtensionOfNeZero t ((i : ℕ) : ℤ) = t i := by
  simpa [periodicExtensionOfNeZero, Fin.periodicIndexOfNeZero_natCast] using
    periodicExtension_apply_natCast n.pos_of_neZero t i

/-- The `[NeZero n]` periodic extension is periodic with period `n`. -/
theorem periodicExtensionOfNeZero_isPeriodic {n : ℕ} [NeZero n] (t : Fin n → α) :
    Function.Periodic (periodicExtensionOfNeZero t) (n : ℤ) := by
  simpa [periodicExtensionOfNeZero] using periodicExtension_isPeriodic n.pos_of_neZero t

/-- For a positive length `n`, the periodic extension of `t : Fin n → α` is `n`-periodic
and agrees with `t` on the base window `0, ..., n - 1`. -/
theorem periodicExtension_spec {n : ℕ} (h : 0 < n) (t : Fin n → α) :
    Function.Periodic (periodicExtension h t) (n : ℤ) ∧
      ∀ i : Fin n, periodicExtension h t ((i : ℕ) : ℤ) = t i := by
  exact ⟨periodicExtension_isPeriodic h t, periodicExtension_apply_natCast h t⟩

/-- The `[NeZero n]` periodic extension of `t : Fin n → α` is `n`-periodic and agrees with
`t` on the base window `0, ..., n - 1`. -/
theorem periodicExtensionOfNeZero_spec {n : ℕ} [NeZero n] (t : Fin n → α) :
    Function.Periodic (periodicExtensionOfNeZero t) (n : ℤ) ∧
      ∀ i : Fin n, periodicExtensionOfNeZero t ((i : ℕ) : ℤ) = t i := by
  exact ⟨periodicExtensionOfNeZero_isPeriodic t, periodicExtensionOfNeZero_apply_natCast t⟩

end Function
