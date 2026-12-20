/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.End

/-!
# A countable-rank subgroup of a rank-two free group

If `a` and `b` are the two free generators, the conjugates `a⁻ⁿ b aⁿ` for
natural numbers `n` freely generate a subgroup. The homomorphism
`FreeGroup.countableRankEmbedding` sends the generator indexed by `n` to
this conjugate, and its injectivity is proved using a permutation action
on `ℤ × FreeGroup ℕ`. On the fibre over zero, the embedded group acts by
left multiplication on the free group on `ℕ`.
-/

public section

namespace FreeGroup

private def shift : Equiv.Perm (ℤ × FreeGroup ℕ) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private def multiplyAtIndex : Equiv.Perm (ℤ × FreeGroup ℕ) where
  toFun p := (p.1, FreeGroup.of p.1.toNat * p.2)
  invFun p := (p.1, (FreeGroup.of p.1.toNat)⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The homomorphism from the countably generated free group to the rank-two free group
that sends generator `n` to `(of true ^ n)⁻¹ * of false * of true ^ n`. -/
@[expose] def countableRankEmbedding : FreeGroup ℕ →* FreeGroup Bool :=
  FreeGroup.lift fun n ↦
    (FreeGroup.of true ^ n)⁻¹ * FreeGroup.of false * FreeGroup.of true ^ n

/-- The conjugates of `of false` by the nonnegative powers of `of true` freely generate
a subgroup of the rank-two free group. -/
theorem countableRankEmbedding_injective :
    Function.Injective countableRankEmbedding := by
  let action : FreeGroup Bool →* Equiv.Perm (ℤ × FreeGroup ℕ) :=
    FreeGroup.lift fun b ↦ if b then shift else multiplyAtIndex
  let ρ : FreeGroup ℕ →* Equiv.Perm (ℤ × FreeGroup ℕ) :=
    action.comp countableRankEmbedding
  have shift_pow (n : ℕ) (z : ℤ) (x : FreeGroup ℕ) :
      (shift ^ n) (z, x) = (z + n, x) := by
    induction n with
    | zero => simp [Equiv.Perm.one_apply]
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [shift, add_assoc]
  have generator (n : ℕ) (x : FreeGroup ℕ) :
      ρ (FreeGroup.of n) (0, x) = (0, FreeGroup.of n * x) := by
    change action (countableRankEmbedding (FreeGroup.of n)) (0, x) = _
    simp only [countableRankEmbedding, FreeGroup.lift_apply_of, _root_.map_mul, _root_.map_inv,
      map_pow, action, ite_true, ite_false, Bool.false_eq_true, Equiv.Perm.mul_apply]
    have h : multiplyAtIndex ((shift ^ n) (0, x)) = (shift ^ n) (0, FreeGroup.of n * x) := by
      simp [multiplyAtIndex, shift_pow]
    rw [h]
    exact (shift ^ n).symm_apply_apply _
  -- On the fiber over zero, the embedded words act by left multiplication.
  have evaluate (g x : FreeGroup ℕ) : ρ g (0, x) = (0, g * x) := by
    induction g using FreeGroup.induction_on generalizing x with
    | one => simp [Equiv.Perm.one_apply]
    | of n => exact generator n x
    | inv_of n ih =>
      apply (ρ (FreeGroup.of n)).injective
      rw [ih, ← Equiv.Perm.mul_apply, ← _root_.map_mul]
      simp [Equiv.Perm.one_apply]
    | mul g h hg hh =>
      rw [_root_.map_mul, Equiv.Perm.mul_apply, hh, hg, mul_assoc]
  intro g h heq
  have heval := congrArg (fun a ↦ action a (0, 1)) heq
  change ρ g (0, 1) = ρ h (0, 1) at heval
  simpa only [evaluate, mul_one, Prod.mk.injEq, true_and] using heval

end FreeGroup
