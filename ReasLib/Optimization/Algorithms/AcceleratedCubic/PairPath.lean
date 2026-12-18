/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairForm
public import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairDecrease
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing two successive interpolations with gradients
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace
open CubicGrowth

/-- A constant-Hessian trajectory in units in which the curvature
bound used by the cubic steps is one. The map u records interpolation
point minus new iterate. -/
structure Path (F : Form E) (o : E) where
  x : ℕ → E
  v : ℕ → E
  u : ℕ → E
  A : ℕ → ℝ
  a_one : A 1 = 1
  a_next : ∀ j, 1 ≤ j → A (j+1) = A j + delta j
  v_one : v 1 = o
  initial : F.grad (x 1) = (‖o-x 1‖/2) • (o-x 1)
  gradient : ∀ j, 1 ≤ j → F.grad (x (j+1)) = ‖u j‖ • u j
  dual : ∀ j, 1 ≤ j → delta j • F.grad (x (j+1)) =
    (3:ℝ) • (momentum o (v j) - momentum o (v (j+1)))
  mix : ∀ j, 1 ≤ j → delta j • (v j-ratio j • u j-F.z) =
    A j • (x (j+1)-x j) + delta j • (x (j+1)-F.z)

namespace Path

variable {F : Form E} {o : E} (m : Path F o) {j : ℕ}

theorem positive (hj : 1 ≤ j) : 0 < m.A j := by
  induction j, hj using Nat.le_induction with
  | base => rw [m.a_one]; norm_num
  | succ k hk ih => rw [m.a_next k hk]; exact add_pos ih (delta_pos k)

theorem force (hj : 1 ≤ j) :
    momentum o (m.v j) - momentum o (m.v (j+1)) =
      (delta j/3*‖m.u j‖) • m.u j := by
  have he := m.dual j hj
  rw [m.gradient j hj] at he
  apply (smul_right_injective E (by norm_num : (3:ℝ) ≠ 0))
  dsimp only
  rw [← he,smul_smul,smul_smul]
  congr 1
  ring

def point (j : ℕ) := m.v j-ratio j • m.u j
def gap (j : ℕ) := m.A j * F.val (m.x j)
def loss (j : ℕ) := m.A j * F.cost (m.x (j+1) - m.x j) + delta j * F.val (m.x (j+1))

theorem loss_nn (hj : 1 ≤ j) : 0 ≤ m.loss j := add_nonneg
  (mul_nonneg (m.positive hj).le (F.cost_nn _)) (mul_nonneg (delta_pos j).le (F.nn _))

theorem pair (hj : 1 ≤ j) :
    3*⟪momentum o (m.v j) - momentum o (m.v (j+1)),m.point j-F.z⟫ =
      m.gap (j+1) - m.gap j + m.loss j := by
  unfold gap loss point
  rw [← real_inner_smul_left,← m.dual j hj,real_inner_smul_left,← real_inner_smul_right,
    m.mix j hj,inner_add_right,real_inner_smul_right,real_inner_smul_right,F.center,F.pair,
    m.a_next j hj]
  ring

theorem previous (hj : 1 ≤ j) (y : E) :
    delta j * ⟪F.grad y,m.point j-F.z⟫ ≤
      m.gap (j+1)-m.gap j + 2*m.loss j + m.A (j+1) * F.cost (y-m.x (j+1)) := by
  have h₁ := F.paired y (m.x (j+1)) (m.x (j+1)-m.x j)
  have h₂ := F.paired y (m.x (j+1)) (m.x (j+1)-F.z)
  rw [F.pair] at h₁
  rw [F.center,F.cost_at] at h₂
  unfold gap loss point
  rw [← real_inner_smul_right,m.mix j hj,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,m.a_next j hj]
  linarith only [mul_le_mul_of_nonneg_left h₁ (m.positive hj).le,
    mul_le_mul_of_nonneg_left h₂ (delta_pos j).le]

theorem pass (hj : 1 ≤ j) :
    3*share (j+1)*⟪momentum o (m.v (j+1)) - momentum o (m.v (j+2)),m.point j-F.z⟫ ≤
      1/5*(m.gap (j+1) - m.gap j + 2*m.loss j + m.loss (j+1)) := by
  rw [mul_comm (3:ℝ),mul_assoc,← real_inner_smul_left,← m.dual (j+1) (Nat.succ_pos j),
    real_inner_smul_left,← mul_assoc,share_step]
  have hl : m.A (j+1) * F.cost (m.x (j+2) - m.x (j+1)) ≤ m.loss (j+1) :=
    le_add_of_nonneg_right (mul_nonneg (delta_pos (j+1)).le (F.nn _))
  linarith only [hl,m.previous hj (m.x (j+2))]

end Path

end AcceleratedCubic.Consecutive
