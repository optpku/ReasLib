/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Newton.CubicComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The inverse-square-root phase of cubic regularization

For a radius bound `u ≤ s²`, add the offset `s⁴` to the scaled gap.
The inverse square root of this sum grows by at least `1/3 - 1/(4s)`
until the fourth-root estimate takes over.
-/

public section

namespace CubicComparison

variable {q u r s : ℝ}

private noncomputable def z (s q : ℝ) : ℝ := Real.sqrt (2 * s ^ 6 / (q + s ^ 4))

private theorem z_pos (hs : 0 < s) (hq : 0 ≤ q) : 0 < z s q := by
  unfold z
  positivity

private theorem z_eq (hs : 0 < s) (hq : 0 ≤ q) :
    z s q ^ 2 * (q + s ^ 4) = 2 * s ^ 6 := by
  unfold z
  rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]

private theorem z_upper (hs : 0 < s) (hq : s ^ 4 ≤ q) : z s q ≤ s := by
  have hp : 0 ≤ q := le_trans (by positivity) hq
  apply le_of_sq_le_sq _ hs.le
  apply (mul_le_mul_iff_left₀ (show 0 < q + s ^ 4 by positivity)).mp
  rw [z_eq hs hp]
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg s)]

private theorem z_lower (hs : 1 ≤ s) (hq : 0 ≤ q) (hi : q ≤ 2 / 3 * s ^ 6) :
    3 / 2 - 1 / (2 * s) ≤ z s q := by
  have hp : 0 < s := by linarith
  have hpoly : (3 * s - 1) ^ 2 * (2 / 3 * s ^ 6 + s ^ 4) ≤
      2 * s ^ 6 * (2 * s) ^ 2 := by
    let x := s - 1
    have hx : 0 ≤ x := sub_nonneg.mpr hs
    rw [← sub_nonneg, show s = x + 1 by unfold x; ring]
    ring_nf
    positivity
  rw [show 3 / 2 - 1 / (2 * s) = (3 * s - 1) / (2 * s) by field_simp]
  apply le_of_sq_le_sq _ (z_pos hp hq).le
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (show 0 < q + s ^ 4 by positivity)).mp
  rw [mul_right_comm (z s q ^ 2), z_eq hp hq]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hi _) (sq_nonneg _)).trans hpoly

/-- The tangent inequality for inverse square root, with denominators cleared. -/
private theorem tangent {P R x y : ℝ} (hP : 0 < P) (hx : 0 < x) (hy : 0 < y)
    (he : x ^ 2 * P = y ^ 2 * R) :
    x * (P - R) ≤ 2 * (y - x) * P := by
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hy)).mp
  have h := mul_nonneg (sq_nonneg (y - x)) (show 0 ≤ (2 * y + x) * P by positivity)
  linarith only [h, congrArg (fun v => x * v) he]

private theorem z_step (hs : 1 ≤ s) (h : Comparison q u r)
    (hu : 0 ≤ u) (hb : u ≤ s ^ 2) (hq : s ^ 4 ≤ q)
    (hi : q ≤ 2 / 3 * s ^ 6) (hr : 0 ≤ r) :
    z s q + (1 / 3 - 1 / (4 * s)) ≤ z s r := by
  have hp : 0 < s := by linarith
  have hq' := hr.trans h.antitone
  have hz := z_pos hp hq'
  have hx : 1 ≤ z s q := by
    refine le_trans ?_ (z_lower hs hq' hi)
    have he : 1 / (2 * s) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have he := z_eq hp hq'
  have hstep := h.damped hu hp hb (by positivity : 0 < 1 / z s q)
    ((div_le_one hz).mpr hx) hq (by field_simp; linarith only [he])
  have ht := tangent (show 0 < q + s ^ 4 by positivity) hz (z_pos hp hr)
    (he.trans (z_eq hp hr).symm)
  have h₁ : s ^ 4 / z s q ≤ (q + s ^ 4) / (2 * s) := by
    field_simp
    apply (mul_le_mul_iff_left₀ hz).mp
    linarith only [he, mul_le_mul_of_nonneg_right (z_upper hp hq)
      (show 0 ≤ s ^ 5 by positivity)]
  have h₂ : 2 / 3 * (q + s ^ 4) - s ^ 4 / z s q ≤ z s q * (q - r) := by
    field_simp at hstep ⊢
    linarith only [hstep]
  apply (mul_le_mul_iff_left₀ (show 0 < q + s ^ 4 by positivity)).mp
  rw [show (q + s ^ 4) / (2 * s) = 2 * (1 / (4 * s)) * (q + s ^ 4) by field_simp; norm_num] at h₁
  linarith only [h₁, h₂, ht]

private theorem budget {n : ℝ} (hs : 1 ≤ s)
    (h : 3 / 2 - 1 / (2 * s) + n * (1 / 3 - 1 / (4 * s)) ≤ s) :
    n + 2 ≤ 3 * s := by
  have hp : 0 < s := by linarith
  field_simp at h
  apply (mul_le_mul_iff_left₀ (show 0 < 4 * s - 3 by linarith)).mp
  linarith only [h, hp]

/-- The count of at most `3s` includes the first trial at the solution and
the step that takes the gap down to `s⁴`. -/
theorem high_phase_of_prefix {Q U : ℕ → ℝ} (hs : 1 ≤ s)
    (hn : ∀ k, 0 ≤ U k)
    (hg : ∀ k, U k ^ 2 ≤ Q k)
    (h : ∀ k, Comparison (Q k) (U k) (Q (k+1)))
    (hb : ∀ k : ℕ, (k : ℝ) + 1 ≤ 3 * s → s ^ 4 < Q k → U k ≤ s ^ 2) :
    ∃ n : ℕ, (n : ℝ) ≤ 3 * s ∧ Q n ≤ s ^ 4 := by
  have hp : 0 < s := by linarith
  have hq (k : ℕ) : 0 ≤ Q k := (sq_nonneg _).trans (hg k)
  by_contra hnone
  have hu (k : ℕ) (hk : (k : ℝ) + 1 ≤ 3 * s) : U k ≤ s ^ 2 :=
    hb k hk (lt_of_not_ge fun he => hnone ⟨k, by linarith, he⟩)
  have hi : Q 1 ≤ 2 / 3 * s ^ 6 := by
    have he : (s ^ 2) ^ 3 = s ^ 6 := by ring
    rw [← he]
    exact (h 0).full.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hn 0) (hu 0 (by push_cast; linarith)) 3) (by norm_num))
  have aux (k : ℕ) :
      s ^ 4 ≤ Q (k+1) ∧ Q (k+1) ≤ 2 / 3 * s ^ 6 ∧
      3 / 2 - 1 / (2 * s) + (k : ℝ) * (1 / 3 - 1 / (4 * s)) ≤ z s (Q (k+1)) := by
    induction k with
    | zero =>
      refine ⟨le_of_not_gt (fun he => hnone ⟨1, by push_cast; linarith, he.le⟩), hi, ?_⟩
      simpa using z_lower hs (hq 1) hi
    | succ k ih =>
      obtain ⟨hl, ht, hz⟩ := ih
      have hk := budget hs (hz.trans (z_upper hp hl))
      have hstep := z_step hs (h (k+1)) (hn _) (hu _ (by push_cast; linarith)) hl ht (hq _)
      refine ⟨le_of_not_gt (fun he => hnone ⟨k+1+1, by push_cast; linarith, he.le⟩),
        (h _).antitone.trans ht, ?_⟩
      push_cast
      linarith only [hstep, hz]
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * s)
  linarith [budget hs ((aux k).2.2.trans (z_upper hp (aux k).1))]

/-- Uniform bounds are a sufficient special case of the prefix criterion. -/
theorem high_phase {Q U : ℕ → ℝ} (hs : 1 ≤ s)
    (hn : ∀ k, 0 ≤ U k)
    (hg : ∀ k, U k ^ 2 ≤ Q k)
    (h : ∀ k, Comparison (Q k) (U k) (Q (k+1))) (hb : ∀ k, U k ≤ s ^ 2) :
    ∃ n : ℕ, (n : ℝ) ≤ 3 * s ∧ Q n ≤ s ^ 4 :=
  high_phase_of_prefix hs hn hg h fun k _ _ => hb k

end CubicComparison
