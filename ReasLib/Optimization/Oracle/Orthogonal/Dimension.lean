/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.Quadratic
public import ReasLib.Optimization.Oracle.BoxLowerBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The natural-logarithm coefficient for at least 49 dimensions

Up to dimension 192 the adaptive support estimate suffices. Above that
threshold the following bounds use flatter axes. For shorter histories it is possible to remember every direction.
For long histories it suffices to remember the last twenty. Each time
interval specifies the memory charge, the number of coordinates kept
for flatness and a lower bound on the resulting block size.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {T : ℕ}

private theorem split_time (T : ℕ) {B : ℕ} (hb : 0 < B) :
    ∃ d : ℕ, d * B ≤ T ∧ T < (d+1)*B :=
  ⟨T / B, Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)⟩

private theorem time_spent {n b B d : ℕ} (hb : b*n ≤ 1000*B) (hd : d*B ≤ T) :
    (n:ℝ) * ((b:ℝ)/1000*d) ≤ T := by
  have h : (b:ℝ)*n ≤ 1000*B := by exact_mod_cast hb
  have he : (d:ℝ)*B ≤ T := by exact_mod_cast hd
  linarith only [he, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg d)]

variable (p : Protocol ι S) (hr : 0 < R) (hm : 0 < M) (hε : 0 < ε)
    (h : Accurate p R M ε T)
include p hr hm hε h

private theorem rangeA (hn : 192 ≤ Fintype.card ι) (hl : 4 * Fintype.card ι ≤ T)
    (hu : T < 5 * Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  let n := Fintype.card ι
  let q := (n + 8) / 9
  let B := n - 6 - q
  have hq : 0 < q := by omega
  have hy : n ≤ 9 * q := by omega
  have hb : 825 * n ≤ 1000 * B := by omega
  have hb' : 0 < B := by omega
  obtain ⟨d,hd,hu'⟩ := split_time T hb'
  have hdm : d ≤ 6 := by
    by_contra! ht
    have he := (Nat.mul_le_mul_right B (show 7 ≤ d by omega)).trans hd
    omega
  have he : (Fintype.card ι : ℝ) ≤ (3:ℝ)^2*q := by
    norm_num
    exact_mod_cast hy
  have hv := Accurate.finite_log p hr hm hε hq (by omega) hd hu' h
    (by norm_num : (0:ℝ) < 3) he log_three
  have hx := time_spent hb hd
  have ha : (4:ℝ) * Fintype.card ι ≤ T := by exact_mod_cast hl
  by_cases hj : d < 5
  · have hj' : (d:ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
    refine le_trans (mul_le_mul_of_nonneg_left
      (show Real.log (M*R/(8*ε)) ≤ 4 by linarith) (Nat.cast_nonneg _)) ?_
    rwa [mul_comm]
  have hj' : (5:ℝ) ≤ d := by exact_mod_cast (le_of_not_gt hj)
  refine (mul_le_mul_of_nonneg_left
    (show Real.log (M*R/(8*ε)) ≤ (825:ℝ)/1000*d by linarith) (Nat.cast_nonneg _)).trans hx

private theorem rangeB (hn : 192 ≤ Fintype.card ι) (hl : 5 * Fintype.card ι ≤ T)
    (hu : T < 12 * Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  let n := Fintype.card ι
  let q := (n + 8) / 9
  let B := n - 14 - q
  have hq : 0 < q := by omega
  have hy : n ≤ 9 * q := by omega
  have hb : 800 * n ≤ 1000 * B := by omega
  have hb' : 0 < B := by omega
  obtain ⟨d,hd,hu'⟩ := split_time T hb'
  have hdm : d ≤ 14 := by
    by_contra! ht
    have he := (Nat.mul_le_mul_right B (show 15 ≤ d by omega)).trans hd
    omega
  have he : (Fintype.card ι : ℝ) ≤ (3:ℝ)^2*q := by
    norm_num
    exact_mod_cast hy
  have hv := Accurate.finite_log p hr hm hε hq (by omega) hd hu' h
    (by norm_num : (0:ℝ) < 3) he log_three
  have hx := time_spent hb hd
  have ha : (5:ℝ) * Fintype.card ι ≤ T := by exact_mod_cast hl
  by_cases hj : d < 6
  · have hj' : (d:ℝ) ≤ 5 := by exact_mod_cast (show d ≤ 5 by omega)
    refine le_trans (mul_le_mul_of_nonneg_left
      (show Real.log (M*R/(8*ε)) ≤ 5 by linarith) (Nat.cast_nonneg _)) ?_
    rwa [mul_comm]
  have hj' : (6:ℝ) ≤ d := by exact_mod_cast (le_of_not_gt hj)
  refine (mul_le_mul_of_nonneg_left
    (show Real.log (M*R/(8*ε)) ≤ (800:ℝ)/1000*d by linarith) (Nat.cast_nonneg _)).trans hx

private theorem rangeC (hn : 192 ≤ Fintype.card ι) (hl : 12 * Fintype.card ι ≤ T)
    (hu : T < 25 * Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  let n := Fintype.card ι
  let q := (n + 24) / 25
  let B := n - 32 - q
  have hq : 0 < q := by omega
  have hy : n ≤ 25 * q := by omega
  have hb : 780 * n ≤ 1000 * B := by omega
  have hb' : 0 < B := by omega
  obtain ⟨d,hd,hu'⟩ := split_time T hb'
  have hdm : d ≤ 32 := by
    by_contra! ht
    have he := (Nat.mul_le_mul_right B (show 33 ≤ d by omega)).trans hd
    omega
  have he : (Fintype.card ι : ℝ) ≤ (5:ℝ)^2*q := by
    norm_num
    exact_mod_cast hy
  have hv := Accurate.finite_log p hr hm hε hq (by omega) hd hu' h
    (by norm_num : (0:ℝ) < 5) he log_five
  have hx := time_spent hb hd
  have ha : (12:ℝ) * Fintype.card ι ≤ T := by exact_mod_cast hl
  by_cases hj : d < 14
  · have hj' : (d:ℝ) ≤ 13 := by exact_mod_cast (show d ≤ 13 by omega)
    refine le_trans (mul_le_mul_of_nonneg_left
      (show Real.log (M*R/(8*ε)) ≤ 12 by linarith) (Nat.cast_nonneg _)) ?_
    rwa [mul_comm]
  have hj' : (14:ℝ) ≤ d := by exact_mod_cast (le_of_not_gt hj)
  refine (mul_le_mul_of_nonneg_left
    (show Real.log (M*R/(8*ε)) ≤ (780:ℝ)/1000*d by linarith) (Nat.cast_nonneg _)).trans hx

private theorem rangeD (hn : 192 ≤ Fintype.card ι) (hl : 25 * Fintype.card ι ≤ T)
    (hu : T < 34 * Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  let n := Fintype.card ι
  let q := (n + 99) / 100
  let B := n - 45 - q
  have hq : 0 < q := by omega
  have hy : n ≤ 100 * q := by omega
  have hb : 750 * n ≤ 1000 * B := by omega
  have hb' : 0 < B := by omega
  obtain ⟨d,hd,hu'⟩ := split_time T hb'
  have hdm : d ≤ 45 := by
    by_contra! ht
    have he := (Nat.mul_le_mul_right B (show 46 ≤ d by omega)).trans hd
    omega
  have he : (Fintype.card ι : ℝ) ≤ (10:ℝ)^2*q := by
    norm_num
    exact_mod_cast hy
  have hv := Accurate.finite_log p hr hm hε hq (by omega) hd hu' h
    (by norm_num : (0:ℝ) < 10) he log_ten
  have hx := time_spent hb hd
  have ha : (25:ℝ) * Fintype.card ι ≤ T := by exact_mod_cast hl
  by_cases hj : d < 33
  · have hj' : (d:ℝ) ≤ 32 := by exact_mod_cast (show d ≤ 32 by omega)
    refine le_trans (mul_le_mul_of_nonneg_left
      (show Real.log (M*R/(8*ε)) ≤ 25 by linarith) (Nat.cast_nonneg _)) ?_
    rwa [mul_comm]
  have hj' : (33:ℝ) ≤ d := by exact_mod_cast (le_of_not_gt hj)
  refine (mul_le_mul_of_nonneg_left
    (show Real.log (M*R/(8*ε)) ≤ (750:ℝ)/1000*d by linarith) (Nat.cast_nonneg _)).trans hx

private theorem rangeE (hn : 192 ≤ Fintype.card ι) (hl : 34 * Fintype.card ι ≤ T) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  let n := Fintype.card ι
  let q := (n + 80) / 81
  let B := n - 20 - q
  have hq : 0 < q := by omega
  have hy : n ≤ 81 * q := by omega
  have hb : 878 * n ≤ 1000 * B := by omega
  have hb' : 0 < B := by omega
  obtain ⟨d,hd,hu'⟩ := split_time T hb'
  have hv := Accurate.recovery_log p hr hm hε hq (by omega) hd hu' h hy
  have hx := time_spent hb hd
  have ha : (34:ℝ) * Fintype.card ι ≤ T := by exact_mod_cast hl
  by_cases hj : d < 39
  · have hj' : (d:ℝ) ≤ 38 := by exact_mod_cast (show d ≤ 38 by omega)
    refine le_trans (mul_le_mul_of_nonneg_left
      (show Real.log (M*R/(8*ε)) ≤ 34 by linarith) (Nat.cast_nonneg _)) ?_
    rwa [mul_comm]
  have hj' : (39:ℝ) ≤ d := by exact_mod_cast (le_of_not_gt hj)
  refine (mul_le_mul_of_nonneg_left
    (show Real.log (M*R/(8*ε)) ≤ (878:ℝ)/1000*d by linarith) (Nat.cast_nonneg _)).trans hx

private theorem initial_range (h₄ : ¬4 * Fintype.card ι ≤ T) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  have hn' : 0 < Fintype.card ι := by omega
  letI : Nonempty ι := Fintype.card_pos_iff.mp hn'
  obtain ⟨d,hd,ht⟩ := split_time T hn'
  obtain ⟨f,z,hf,hl,_,hz,hz',ho⟩ := p.box_instance hm hr (by rwa [mul_comm] : T < Fintype.card ι * (d+1))
  have hprice := ho.trans (h _ _ hf hl hz)
  rw [hz', zero_add] at hprice
  have he := budget_first_four hm hr hε (by rwa [mul_comm] : Fintype.card ι * d ≤ T) hprice
  by_cases hh : Real.log (M * R / (8 * ε)) ≤ 4
  · rwa [min_eq_right hh] at he
  · rw [min_eq_left (le_of_not_ge hh)] at he
    have hfail : (T:ℝ) < 4 * Fintype.card ι := by exact_mod_cast (lt_of_not_ge h₄)
    linarith

/-- The unit coefficient on the natural logarithm, for all positive
accuracies and arbitrary exact-value protocols in dimension at least 49. -/
theorem Accurate.large_dimension (hn : 49 ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  by_cases h₄ : 4 * Fintype.card ι ≤ T
  · by_cases hlo : Fintype.card ι ≤ 192
    · exact Accurate.intermediate p hr hm hε h hn hlo h₄
    have hn : 192 ≤ Fintype.card ι := by omega
    by_cases h₅ : 5 * Fintype.card ι ≤ T
    · by_cases h₁₂ : 12 * Fintype.card ι ≤ T
      · by_cases h₂₅ : 25 * Fintype.card ι ≤ T
        · by_cases h₃₄ : 34 * Fintype.card ι ≤ T
          · exact rangeE p hr hm hε h hn h₃₄
          · exact rangeD p hr hm hε h hn h₂₅ (by omega)
        · exact rangeC p hr hm hε h hn h₁₂ (by omega)
      · exact rangeB p hr hm hε h hn h₅ (by omega)
    · exact rangeA p hr hm hε h hn h₄ (by omega)
  exact initial_range p hr hm hε h h₄

/-- The printed logarithm through 0.42 n² queries, or through four full rounds,
whichever is longer. This includes the transition at the exact endpoint. -/
theorem Accurate.quadratic :
    (Fintype.card ι : ℝ) * min (max 4 (0.42 * (Fintype.card ι:ℝ))) (Real.log (M*R/(8*ε))) ≤ T := by
  have hmin := mul_le_mul_of_nonneg_left
    (min_le_right (max 4 (0.42 * (Fintype.card ι:ℝ))) (Real.log (M*R/(8*ε))))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  by_cases h₄ : 4 * Fintype.card ι ≤ T
  · by_cases hn : 49 ≤ Fintype.card ι
    · exact hmin.trans (Accurate.large_dimension p hr hm hε h hn)
    by_cases hs : (T:ℝ) < 0.42 * (Fintype.card ι:ℝ)^2
    · exact hmin.trans (Accurate.small_range p hr hm hε h (by omega) h₄ hs)
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))).trans ?_
    have ht : 4 * (Fintype.card ι:ℝ) ≤ T := by exact_mod_cast h₄
    rcases le_total 4 (0.42 * (Fintype.card ι:ℝ)) with h₁|h₁
    · rw [max_eq_right h₁]
      linarith
    · rw [max_eq_left h₁, mul_comm]
      exact ht
  exact hmin.trans (initial_range p hr hm hε h h₄)

end ValueAdversary.Orthogonal
