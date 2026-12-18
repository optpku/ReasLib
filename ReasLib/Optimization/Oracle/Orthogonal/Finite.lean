/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite sequence of orthogonal blocks

Keep all earlier axes. At level k+1 both the displacement and the
coefficient of the new axis are the square root of 2^(k+1), whereas
the squared radius of the continuation is 2^(k+1)-1. Their difference
gives exactly one unit of separation at the comparison point.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

namespace Finite

def size (k : ℕ) : ℝ := Real.sqrt (2 * (2:ℝ)^k - 1)
def length (k : ℕ) : ℝ := Real.sqrt ((2:ℝ)^k)
def width (k : ℕ) : ℝ := 7 / 2 * length k - 5 / 2

theorem length_pos (k : ℕ) : 0 < length k := by unfold length; positivity

theorem length_sq (k : ℕ) : length k ^ 2 = (2:ℝ)^k := Real.sq_sqrt (by positivity)

theorem size_sq (k : ℕ) : size k ^ 2 = 2 * (2:ℝ)^k - 1 := by
  apply Real.sq_sqrt
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]

theorem size_pos (k : ℕ) : 0 < size k := by
  unfold size
  apply Real.sqrt_pos.mpr
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]

theorem width_pos (k : ℕ) : 0 < width k := by
  have h : 1 ≤ length k := by
    rw [← sq_le_sq₀ zero_le_one (length_pos k).le, length_sq, one_pow]
    exact one_le_pow₀ (by norm_num)
  unfold width
  linarith

theorem width_succ (k : ℕ) : width k + length (k+1) ≤ width (k+1) := by
  have h : 7 * length k ≤ 5 * length (k+1) := by
    have he := length_pos (k+1)
    have hf := length_pos k
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, length_sq, length_sq,
      pow_succ (2 : ℝ) k]
    linarith [show 0 < (2:ℝ)^k by positivity]
  unfold width
  linarith

def plan (d : ℕ) : Plan d d where
  r := {
    θ := fun _ => 0
    η := 1
    one_le := le_rfl
    lo := by simp
    hi := by simp
    relax := by simp
    forget := Or.inl le_rfl
  }
  p := size
  h := fun _ => 0
  loss := 0
  certified := Rule.basic _
  b := fun k _ => length (k+1)
  step := fun k => length (k+1)
  radius := size
  spread := width
  err := fun k i => if d ≤ k+i then size (k+i-d) else 0
  gain := 1
  gain_pos := zero_lt_one
  gain_le := le_rfl
  p0 := by norm_num [size]
  p_pos := size_pos
  h_pos := by simp
  lower k _ _ _ _ := by simpa using (length_pos (k+1)).le
  step_pos k := (length_pos _).le
  radius0 := by norm_num [size]
  radius_pos k := (size_pos _).le
  spread0 := by norm_num [width, length]
  spread_pos := width_pos
  err_pos k i := by split; exact (size_pos _).le; exact le_rfl
  budget k _ t _ _ := by
    change size k ^ 2 * (1 ^ 2 - 0 * t ^ 2) + length (k+1)^2 ≤ size (k+1)^2
    rw [zero_mul, sub_zero, one_pow, mul_one, size_sq, size_sq, length_sq, pow_succ]
    linarith
  height k _ := by simp
  reach k hk := by
    rw [size_sq, size_sq, length_sq, if_neg (by omega), pow_succ]
    linarith
  width k _ := width_succ k
  earlier k _ i _ := by rw [show k+1+i = k+(i+1) by omega]
  expire k _ := by simp
  margin k hk t _ ht := by
    have h : size k * (t * size k) ≤ size k ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (size_pos _).le ht) (size_pos _).le
    rw [if_neg (by omega), zero_add, zero_sub, mul_neg, ← sq, length_sq, pow_succ]
    linarith only [h, size_sq k]

theorem cost (k : ℕ) : size k * width k ≤ 5 * (2:ℝ)^k := by
  have hl := length_pos k
  have hn := size_pos k
  have hu : size k ≤ 10/7 * length k := by
    rw [← sq_le_sq₀ hn.le (by positivity), size_sq, mul_pow, length_sq]
    linarith [show 0 < (2:ℝ)^k by positivity]
  refine (mul_le_mul_of_nonneg_right hu (width_pos k).le).trans ?_
  unfold width
  rw [← length_sq k]
  nlinarith

end Finite

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {q d B T : ℕ}

/-- Exact finite-horizon estimate with memory d. -/
theorem Accurate.finite (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hq : 0 < q) (hc : d + B + q ≤ Fintype.card ι) (hlo : d * B ≤ T)
    (hhi : T < (d+1)*B) (h : Accurate p R M ε T) :
    M*R * Real.sqrt q ≤ ε * Real.sqrt (Fintype.card ι) *
      (Finite.size d * Finite.width d) := by
  simpa only [Finite.plan, mul_one] using (Finite.plan d).price p hr hm hq hc hlo hhi h

end ValueAdversary.Orthogonal
