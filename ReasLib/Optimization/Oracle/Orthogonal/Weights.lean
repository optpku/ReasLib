/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Count
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical bounds for seven previous centers

Slopes A and B are measured relative to the current step. The last
seven moves have no displacement remainder, so their height allowance
is zero. The estimates become geometric after thirteen moves.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace


def A : ℕ → ℝ
  | 0 => 1
  | 1 => 1.13511
  | 2 => 1.13251
  | 3 => 1.10249
  | 4 => 1.05305
  | 5 => 1.00582
  | 6 => 0.96072
  | 7 => 0.91764
  | 8 => 0.92918
  | 9 => 0.93939
  | 10 => 0.94877
  | 11 => 0.95755
  | 12 => 0.96586
  | _+13 => 0.97

def B : ℕ → ℝ
  | 0 => 0.91231
  | 1 => 0.83356
  | 2 => 0.79399
  | 3 => 0.74462
  | 4 => 0.71122
  | 5 => 0.67933
  | 6 => 0.64887
  | 7 => 0.69228
  | 8 => 0.69901
  | 9 => 0.70542
  | 10 => 0.71154
  | 11 => 0.71737
  | _+12 => 0.715327

def cap (k : ℕ) : ℝ :=
  if k < 8 then 0 else if k < 13 then 0.067 else if k = 13 then 0.05925 else 0.0570263

def short (k : ℕ) : ℝ := if k = 0 then 1 else if k = 1 then 1.208 else 1.35322
def residue (k : ℕ) : ℝ := if k < 7 then 0 else 1.41606 * 0.67539^7

variable (k : ℕ)

private theorem tailA (hk : 13 ≤ k) : A k = 0.97 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  rfl

private theorem tailB (hk : 12 ≤ k) : B k = 0.715327 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm]
  rfl

set_option maxHeartbeats 1200000 in
private theorem rates :
    0 < A k ∧ A k ≤ 1.136 ∧ (6 ≤ k → A k ≤ 0.97) ∧
    0.67539 * A k ≤ B k ∧ 0.67539 * A k ≤ A (k+1) ∧
    (0.67539 * A k)^2 + B k ^ 2 ≤ A (k+1) ^ 2 := by
  by_cases hk : 13 ≤ k
  · rw [tailA k hk,
      tailA _ (by omega),
      tailB k (by omega)]
    norm_num
  interval_cases k <;> norm_num [A,B]

private theorem caps :
    0 ≤ cap k ∧ cap k ≤ 0.067 := by
  unfold cap
  split_ifs <;> norm_num

private theorem rise :
    cap k * 0.67539^16 + A k * 0.67539^8 * 1.35474 ≤ cap (k+8) := by
  by_cases hk : 6 ≤ k
  · rw [show cap (k+8) = 0.0570263 by unfold cap; split_ifs <;> first | rfl | omega]
    linarith only [(caps k).2, (rates k).2.2.1 hk]
  interval_cases k <;> norm_num [A,cap]

set_option maxHeartbeats 1200000 in
private theorem balance :
    cap (k+1) + A k * short k * 0.67539^2 - B k +
      A (k+1) * (residue k * 0.67539) ≤ -(0.67539:ℝ)^(2*(k+1)) := by
  by_cases hk : 13 ≤ k
  · rw [tailA k hk, tailA (k+1) (by omega),
      show cap (k+1) = 0.0570263 by unfold cap; split_ifs <;> first | rfl | omega,
      tailB k (by omega),
      show short k = 1.35322 by unfold short; split_ifs <;> first | rfl | omega,
      show residue k = 1.41606 * 0.67539^7 by unfold residue; split_ifs <;> first | rfl | omega]
    have hm : (0.67539:ℝ)^(2*(k+1)) ≤ (0.67539:ℝ)^28 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith only [hm]
  interval_cases k <;> norm_num [cap, A, B, short, residue]

def s (k : ℕ) := (100000/67539 : ℝ)^k
def p (k : ℕ) := A k * s k
def b (k : ℕ) := B k * s (k+1)
def H (k : ℕ) := cap k * s k ^ 2
def rad (k : ℕ) := 1.41606 * s k
def mass (j : ℕ) := (1 - (0.67539 : ℝ)^(2*j)) / (1 - (0.67539 : ℝ)^2)

theorem s_step : s k = 0.67539 * s (k+1) := by
  unfold s
  rw [pow_succ]
  ring

theorem s_add (j : ℕ) : s (k+j) = s k * s j := by
  exact pow_add _ _ _

theorem one_s : 1 ≤ s k := one_le_pow₀ (by norm_num)

theorem s_pos : 0 < s k := zero_lt_one.trans_le (one_s _)

theorem p_pos : 0 < p k := mul_pos (rates k).1 (s_pos k)

theorem b_le : p k ≤ b k := by
  unfold p b
  rw [s_step k]
  linarith only [mul_le_mul_of_nonneg_right (rates k).2.2.2.1 (s_pos (k+1)).le]

theorem grow : p k ≤ p (k+1) := by
  unfold p
  rw [s_step k]
  linarith only [mul_le_mul_of_nonneg_right (rates k).2.2.2.2.1 (s_pos (k+1)).le]

theorem one_p : 1 ≤ p k := by
  induction k with
  | zero => norm_num [p,A,s]
  | succ k ih => exact ih.trans (grow k)

theorem budget : p k ^ 2 + b k ^ 2 ≤ p (k+1) ^ 2 := by
  unfold p b
  rw [s_step k]
  linarith only [mul_le_mul_of_nonneg_right (rates k).2.2.2.2.2 (sq_nonneg (s (k+1)))]

theorem H_pos : 0 ≤ H k := mul_nonneg (caps k).1 (sq_nonneg _)

theorem height : H k + p k * (1.35474 * s (k+8)) ≤ H (k+8) := by
  have hs : s k = 0.67539^8 * s (k+8) := by
    rw [s_add k, show s 8 = (100000/67539:ℝ)^8 from rfl]
    ring
  unfold H p
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_right (rise k) (sq_nonneg (s (k+8)))]

theorem margin :
    H (k+1) + p k * (short k * s k) - b k * s (k+1)
      + p (k+1) * (residue k * s k) ≤ -1 := by
  have h := mul_le_mul_of_nonneg_right (balance k) (sq_nonneg (s (k+1)))
  have he : (0.67539:ℝ)^(2*(k+1)) * s (k+1)^2 = 1 := by
    unfold s
    rw [Nat.mul_comm, pow_mul, ← mul_pow, ← mul_pow]
    norm_num
  unfold H b p
  rw [s_step k]
  linarith only [h,he]

theorem mass_step (j : ℕ) : mass (j+1) = 1 + 0.67539^2 * mass j := by
  unfold mass
  rw [Nat.mul_add, Nat.mul_one, pow_add]
  ring

theorem exact_cost :
    p k * rad k = A k * 1.41606 * (10000000000/4561516521 : ℝ)^k := by
  unfold p rad
  rw [show (10000000000/4561516521:ℝ) = (100000/67539:ℝ) * (100000/67539:ℝ)
    by norm_num, mul_pow]
  change _ = _ * (s k * s k)
  ring

theorem short_cost (hk : 6 ≤ k) :
    p k * rad k ≤ (0.97 * 1.41606) * (10000000000/4561516521 : ℝ)^k := by
  rw [exact_cost]
  gcongr
  exact (rates k).2.2.1 hk

theorem cost :
    p k * rad k ≤ (9/4 * 1.4152) * (1600/729 : ℝ)^k := by
  rw [exact_cost]
  apply mul_le_mul _ (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    (by positivity) (by norm_num)
  linarith only [(rates k).2.1]


end ValueAdversary.Orthogonal.Centers
