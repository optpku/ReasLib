/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.LineSearch.EscapingGradient.Plane
public import ReasLib.Optimization.LineSearch.Step
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Unique steepest descent steps with constant nonzero gradient norm -/

public section

noncomputable section

open Real

namespace LineSearch.EscapingGradient

open Filter

/-- The points (0,0), (1,0), (1,1), (2,1), (2,2), ... -/
def point (k : ℕ) : E := pair ((k+1)/2 : ℕ) (k/2 : ℕ)

def direction (k : ℕ) : E := -gradient objective (point k)

lemma even_point (j : ℕ) : point (2*j) = pair j j := by
  rw [point, show (2*j+1)/2 = j by omega, show 2*j/2 = j by omega]

lemma odd_point (j : ℕ) : point (2*j+1) = pair (j+1:ℕ) j := by
  rw [point, show (2*j+1+1)/2 = j+1 by omega, show (2*j+1)/2 = j by omega]

lemma parity (k : ℕ) : (∃ j, k = 2*j) ∨ (∃ j, k = 2*j+1) := by
  by_cases h : k % 2 = 0
  · exact Or.inl ⟨k/2, by omega⟩
  · exact Or.inr ⟨k/2, by omega⟩

lemma even_direction (j : ℕ) : direction (2*j) = pair 2 0 := by
  rw [direction, even_point, grad_grid]
  ext i
  fin_cases i <;> simp

lemma odd_direction (j : ℕ) : direction (2*j+1) = pair 0 2 := by
  rw [direction, odd_point, grad_grid]
  ext i
  fin_cases i <;> simp

theorem grad_norm (k : ℕ) : ‖gradient objective (point k)‖ = 2 := by
  have h : ‖direction k‖ ^ 2 = 4 := by
    rw [← real_inner_self_eq_norm_sq, dot]
    rcases parity k with ⟨j,rfl⟩|⟨j,rfl⟩ <;> norm_num [even_direction, odd_direction]
  rw [direction, norm_neg] at h
  nlinarith [norm_nonneg (gradient objective (point k))]

lemma on_even_line (j : ℕ) (t : ℝ) :
    point (2*j) + t • direction (2*j) = pair (j+2*t) j := by
  rw [even_point, even_direction]
  ext i
  fin_cases i <;> simp [mul_comm]

lemma on_odd_line (j : ℕ) (t : ℝ) :
    point (2*j+1) + t • direction (2*j+1) = pair (j+1:ℕ) (j+2*t) := by
  rw [odd_point, odd_direction]
  ext i
  fin_cases i <;> simp [mul_comm]

theorem update (k : ℕ) : point (k+1) = point k + (1/2:ℝ) • direction k := by
  rcases parity k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [odd_point, on_even_line]
    norm_num
  · rw [show 2*j+1+1 = 2*(j+1) by omega, even_point, on_odd_line]
    norm_num

/-- The indicated step strictly beats every other point on the entire
line, so the run does not rely on a tie-breaking convention. -/
theorem strict_step (k : ℕ) {t : ℝ} (ht : t ≠ 1/2) :
    profile objective (point k) (direction k) (1/2) <
      profile objective (point k) (direction k) t := by
  rw [profile_apply, profile_apply, ← update]
  rcases parity k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [odd_point, on_even_line]
    exact horizontal j (by intro h; apply ht; linarith)
  · rw [show 2*j+1+1 = 2*(j+1) by omega, even_point, on_odd_line]
    exact vertical (j+1) (by intro h; push_cast at h; apply ht; linarith)

theorem step_exact (k : ℕ) :
    IsExactLineSearchStep objective (point k) (direction k) (1/2) := by
  refine ⟨⟨by norm_num, strict_step k (by norm_num)⟩, ?_⟩
  intro t _
  rcases eq_or_ne t (1/2) with h|h
  · subst t; exact le_refl (profile objective (point k) (direction k) (1/2))
  · exact (strict_step k h).le

theorem gap (k : ℕ) : 9/4 < objective (point k) := by
  rcases parity k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [even_point, on_row, H_nat]
    linarith [exp_pos (-(j:ℝ))]
  · rw [odd_point, on_row, H_nat, H_nat]
    push_cast
    linarith [exp_pos (-(j:ℝ)), exp_pos (-((j:ℝ)+1))]

theorem escape : Tendsto (fun k => ‖point k‖) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨n,hn⟩ := exists_nat_gt b
  filter_upwards [eventually_ge_atTop (2*n)] with k hk
  have h : n ≤ k/2 := by omega
  have h' : b ≤ (↑(k/2 : ℕ) : ℝ) := hn.le.trans (Nat.cast_le.mpr h)
  have hl := PiLp.norm_apply_le (point k) 1
  rw [Real.norm_eq_abs, point, pair_one, abs_of_nonneg (Nat.cast_nonneg _)] at hl
  exact h'.trans hl

/-- Even an analytic function with a unique global minimizer can admit
strict exact steepest descent steps that go to infinity with a fixed
nonzero gradient norm and a positive optimality gap. -/
theorem exists_escaping_steepest_descent :
    ∃ (f : E → ℝ) (z : E) (x : ℕ → E), (∀ r : WithTop ℕ∞, ContDiff ℝ r f) ∧
      f z = 0 ∧ (∀ y, y ≠ z → 0 < f y) ∧
      Tendsto (fun k => ‖x k‖) atTop atTop ∧
      ∀ k, ‖gradient f (x k)‖ = 2 ∧ 9/4 < f (x k) ∧
        x (k+1) = x k + (1/2:ℝ) • (-gradient f (x k)) ∧
        IsExactLineSearchStep f (x k) (-gradient f (x k)) (1/2) ∧
        ∀ t : ℝ, t ≠ 1/2 → f (x (k+1)) < f (x k + t • (-gradient f (x k))) := by
  refine ⟨objective, minimizer, point, smooth, best, strict_best, escape, fun k =>
    ⟨grad_norm k, gap k, update k, step_exact k, ?_⟩⟩
  intro t ht
  rw [update]
  exact strict_step k ht

end LineSearch.EscapingGradient
