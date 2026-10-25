/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Real

/-- The two odd quarter-turn cosine increments are expressed by sine and cosine. -/
private lemma cos_quarter_turn_increments (θ : ℝ) :
    (Real.cos (θ + Real.pi / 2) - Real.cos θ = -(Real.sin θ + Real.cos θ)) ∧
      (Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ = Real.sin θ - Real.cos θ) := by
  constructor
  · calc
      Real.cos (θ + Real.pi / 2) - Real.cos θ = -Real.sin θ - Real.cos θ := by
        rw [Real.cos_add_pi_div_two]
      _ = -(Real.sin θ + Real.cos θ) := by ring_nf
  · have hcos : Real.cos (θ + 3 * Real.pi / 2) = Real.sin θ := by
      calc
        Real.cos (θ + 3 * Real.pi / 2) = Real.cos ((θ + Real.pi) + Real.pi / 2) := by ring_nf
        _ = -Real.sin (θ + Real.pi) := by
              simpa using Real.cos_add_pi_div_two (θ + Real.pi)
        _ = Real.sin θ := by simp [Real.sin_add_pi]
    calc
      Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ = Real.sin θ - Real.cos θ := by
        rw [hcos]

/-- At every real phase, one of the shifts by π/2 or 3π/2 changes cosine by at least one in absolute value. -/
lemma exists_quarter_turn_cos_sub_ge_one (θ : ℝ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤ |Real.cos (θ + (j : ℝ) * Real.pi / 2) - Real.cos θ| := by
  rcases cos_quarter_turn_increments θ with ⟨hquarter, hthreeQuarter⟩
  let u : ℝ := |Real.sin θ + Real.cos θ|
  let v : ℝ := |Real.sin θ - Real.cos θ|
  have hsum : u ^ 2 + v ^ 2 = 2 := by
    have hu_sq : u ^ 2 = (Real.sin θ + Real.cos θ) ^ 2 := by
      simp [u, sq_abs]
    have hv_sq : v ^ 2 = (Real.sin θ - Real.cos θ) ^ 2 := by
      simp [v, sq_abs]
    rw [hu_sq, hv_sq]
    ring_nf
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hmax : 1 ≤ max u v := by
    by_contra h
    have hlt : max u v < 1 := lt_of_not_ge h
    have hu_lt : u < 1 := lt_of_le_of_lt (le_max_left u v) hlt
    have hv_lt : v < 1 := lt_of_le_of_lt (le_max_right u v) hlt
    have hu_sq_lt : u ^ 2 < 1 := by
      have hu_nonneg : 0 ≤ u := by
        simp [u]
      nlinarith
    have hv_sq_lt : v ^ 2 < 1 := by
      have hv_nonneg : 0 ≤ v := by
        simp [v]
      nlinarith
    have hsum_lt : u ^ 2 + v ^ 2 < 2 := by
      nlinarith
    linarith
  by_cases huv : u ≤ v
  · have hv_ge : 1 ≤ v := by
      calc
        1 ≤ max u v := hmax
        _ = v := max_eq_right huv
    refine ⟨3, by simp, ?_⟩
    have hrewrite :
        |Real.cos (θ + (3 : ℝ) * Real.pi / 2) - Real.cos θ| = v := by
      calc
        |Real.cos (θ + (3 : ℝ) * Real.pi / 2) - Real.cos θ|
            = |Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ| := by ring_nf
        _ = |Real.sin θ - Real.cos θ| := by rw [hthreeQuarter]
        _ = v := by simp [v]
    simpa [hrewrite] using hv_ge
  · have hvu : v ≤ u := le_of_not_ge huv
    have hu_ge : 1 ≤ u := by
      calc
        1 ≤ max u v := hmax
        _ = u := max_eq_left hvu
    refine ⟨1, by simp, ?_⟩
    have hrewrite :
        |Real.cos (θ + Real.pi / 2) - Real.cos θ| = u := by
      calc
        |Real.cos (θ + Real.pi / 2) - Real.cos θ| = |-Real.sin θ - Real.cos θ| := by
          rw [Real.cos_add_pi_div_two]
        _ = |-(Real.sin θ + Real.cos θ)| := by ring_nf
        _ = |Real.sin θ + Real.cos θ| := by simpa using abs_neg (Real.sin θ + Real.cos θ)
        _ = u := by simp [u]
    have hu_goal : 1 ≤ |Real.cos (θ + Real.pi / 2) - Real.cos θ| := by
      simpa [hrewrite] using hu_ge
    simpa using hu_goal

/-- Every positive zero of real sine is at least π. -/
lemma pi_le_of_pos_of_sin_eq_zero
    (t : ℝ) (ht_pos : 0 < t) (ht_sin : Real.sin t = 0) :
    Real.pi ≤ t := by
  rcases (Real.sin_eq_zero_iff.mp ht_sin) with ⟨n, hn⟩
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    have hmul_pos : 0 < (n : ℝ) * Real.pi := by
      simpa [hn] using ht_pos
    exact (mul_pos_iff_of_pos_right Real.pi_pos).mp hmul_pos
  have hn_pos_int : (0 : ℤ) < n := Int.cast_pos.mp hn_pos_real
  have hn_ge_one : (1 : ℤ) ≤ n := Int.add_one_le_iff.mpr hn_pos_int
  have hn_ge_one_real : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn_ge_one
  have hmul_le : Real.pi ≤ (n : ℝ) * Real.pi := by
    calc
      Real.pi = (1 : ℝ) * Real.pi := by ring
      _ ≤ (n : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right hn_ge_one_real (le_of_lt Real.pi_pos)
  calc
    Real.pi ≤ (n : ℝ) * Real.pi := hmul_le
    _ = t := hn

/-- The infimum of the positive real zeros of sine is π. -/
lemma sInf_pos_sin_zero_eq_pi :
    sInf {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0} = Real.pi := by
  let S : Set ℝ := {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0}
  have hS_nonempty : Set.Nonempty S := by
    refine ⟨Real.pi, ?_⟩
    exact ⟨Real.pi_pos, Real.sin_pi⟩
  have hS_bddBelow : BddBelow S := by
    refine ⟨0, ?_⟩
    intro t ht
    exact le_of_lt ht.1
  have hpi_mem : Real.pi ∈ S := by
    exact ⟨Real.pi_pos, Real.sin_pi⟩
  have hsInf_le_pi : sInf S ≤ Real.pi := csInf_le hS_bddBelow hpi_mem
  have hpi_le_sInf : Real.pi ≤ sInf S := by
    refine le_csInf hS_nonempty ?_
    intro t ht
    exact pi_le_of_pos_of_sin_eq_zero t ht.1 ht.2
  have hsInf_eq_pi : sInf S = Real.pi := le_antisymm hsInf_le_pi hpi_le_sInf
  simpa [S] using hsInf_eq_pi

end Real
