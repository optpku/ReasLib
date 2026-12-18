/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centers of successive translations

Record the origin as index zero and the earlier centers relative to
that origin. The new direction is perpendicular to the first seven
recorded displacements. At index eight the Lipschitz bound alone is
sufficient, so this center can be dropped from the next set of constraints.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal.Centers

open scoped RealInnerProductSpace

variable {d k j : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Trace (E : Type*) [NormedAddCommGroup E] (d k : ℕ) where
  c : ℕ → E
  zero : c 0 = 0
  past : ∀ j, d ≤ k+j → c (j+1) = c j
  size : ∀ j, j ≤ 7 → 0.5438483479 * ‖c j‖^2 ≤ s (k+j)^2 - s k ^ 2

namespace Trace

def empty (E : Type*) [NormedAddCommGroup E] (d : ℕ) : Trace E d d where
  c := fun _ => 0
  zero := rfl
  past := by simp
  size j _ := by
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have h : s d ≤ s (d+j) := by
      rw [s_add]
      exact le_mul_of_one_le_right (s_pos d).le (one_s j)
    linarith only [pow_le_pow_left₀ (s_pos d).le h 2]

def Free (w : Trace E d k) (u : E) := ‖u‖ = 1 ∧ ∀ i, i ≤ 7 → ⟪u,w.c i⟫ = 0

variable (w : Trace E d (k+1)) {u : E}

def next (u : E) : ℕ → E
  | 0 => 0
  | i+1 => w.c i + s (k+1) • u

theorem size_next (hu : w.Free u) (j : ℕ) (hj : j ≤ 8) :
    0.5438483479 * ‖w.next u j‖ ^ 2 ≤ s (k+j)^2 - s k ^ 2 := by
  cases j with
  | zero => simp [next]
  | succ j =>
    have hh := w.size j (by omega)
    rw [next, norm_add_sq_real, real_inner_smul_right, real_inner_comm u, hu.2 j (by omega),
      norm_smul, hu.1, Real.norm_of_nonneg (s_pos _).le, s_step k,
      show k+(j+1) = k+1+j by omega]
    linarith only [hh]

theorem cost_next (hu : w.Free u) : ‖w.next u 8‖ ≤ 1.35474 * s (k+8) := by
  have h := w.size_next hu 8 le_rfl
  have hp := s_pos (k+8)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), s_add, show s 8 = (100000/67539:ℝ)^8 from rfl]
  rw [s_add, show s 8 = (100000/67539:ℝ)^8 from rfl] at h
  linarith only [h, sq_nonneg (s k)]

def push (hk : k < d) (hu : w.Free u) : Trace E d k where
  c := w.next u
  zero := rfl
  past j hj := by
    cases j with
    | zero => omega
    | succ i => rw [next, next, w.past i (by omega)]
  size j hj := w.size_next hu j (by omega)

theorem next_orth {y : E}
    (h : ⟪y,w.next u 1⟫ = 0) : ⟪u,y⟫ = 0 := by
  rw [next, w.zero, zero_add, real_inner_smul_right, real_inner_comm] at h
  exact (mul_eq_zero.mp h).resolve_left (s_pos _).ne'

end Trace

end ValueAdversary.Orthogonal.Centers
