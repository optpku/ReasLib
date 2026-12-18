/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.PairPath
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All iterates of the accelerated cubic method for quadratic objectives
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Consecutive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped RealInnerProductSpace
open CubicGrowth

namespace Path

variable {F : Form E} {o : E} (m : Path F o) {j : ℕ}

/-- The potential at the edge from index j to j+1.
The negative contribution is from the previous objective value. -/
def potential (j : ℕ) :=
  m.gap (j+1) - 1/5*m.gap j + 4/5*m.loss j +
    (1-share j)*remainderAt o (m.v (j+1)) F.z +
    5/9*‖m.point j-m.v (j+1)‖^3

theorem start : m.potential 1 ≤ 44/45*‖o-F.z‖^3 := by
  have hp := m.pair (show 1 ≤ 1 from le_rfl)
  have h := m.force (show 1 ≤ 1 from le_rfl)
  rw [m.v_one] at h hp
  have ht := first F.z h
  unfold point at hp
  rw [m.v_one] at hp
  have hb : m.gap 1 ≤ 1/27*‖o-F.z‖^3 := by
    rw [gap,m.a_one,one_mul]
    exact F.initial m.initial
  rw [potential,point,m.v_one]
  linarith only [ht,hp,hb,m.loss_nn (show 1 ≤ 1 from le_rfl),pow_nonneg (norm_nonneg (o-F.z)) 3]

theorem decrease (hj : 1 ≤ j) : m.potential (j+1) ≤ m.potential j := by
  have ha := forward (Nat.succ_pos j) F.z (m.point j) (m.force (Nat.succ_pos j))
  have hp := m.pair (Nat.succ_pos j)
  have hn := mul_le_mul_of_nonneg_right (share_mono j)
    (remainder_nn o (m.v (j+1)) F.z)
  have ht := m.pass hj
  unfold potential point
  unfold point at hp ha ht
  linarith only [ha,hp,ht,hn,m.loss_nn hj]

theorem dominates (hj : 1 ≤ j) :
    11/15 * m.gap (j+1) ≤ m.potential j := by
  have h := mul_le_mul_of_nonneg_left (F.absorb (m.x j) (m.x (j+1))) (m.positive hj).le
  have h₁ := mul_nonneg (delta_pos j).le (F.nn (m.x (j+1)))
  have h₂ := mul_nonneg (show 0 ≤ 1-share j by linarith only [(share_bounds j).2])
    (remainder_nn o (m.v (j+1)) F.z)
  rw [potential,gap,gap,loss,m.a_next j hj]
  linarith only [h,h₁,h₂,pow_nonneg (norm_nonneg (m.point j-m.v (j+1))) 3]

theorem bound (hj : 1 ≤ j) : m.potential j ≤ 44/45*‖o-F.z‖^3 := by
  induction j, hj using Nat.le_induction with
  | base => exact m.start
  | succ k hk ih => exact (m.decrease hk).trans ih

/-- All positive indices satisfy the rate with the original
regularization factors and the original numerator eight. -/
theorem rate_bound (hj : 1 ≤ j) : m.A j * F.val (m.x j) ≤ 4/3*‖o-F.z‖^3 := by
  rcases hj.eq_or_lt with rfl|hh
  · rw [m.a_one,one_mul]
    linarith only [F.initial m.initial,pow_nonneg (norm_nonneg (o-F.z)) 3]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hk : 1 ≤ k := by omega
  change m.gap (k+1) ≤ _
  linarith only [m.dominates hk,m.bound hk]

end Path

end AcceleratedCubic.Consecutive
