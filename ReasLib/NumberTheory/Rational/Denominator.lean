/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section

/-- A natural multiple of a rational number is an integer cast whenever the rational denominator divides the multiplier. -/
public lemma Rat.exists_intCast_natCast_mul_of_den_dvd
    (q : ℚ) (N : ℕ) (hden_dvd : q.den ∣ N) :
    ∃ m : ℤ, ((N : ℝ) * (q : ℝ)) = (m : ℝ) := by
  rcases hden_dvd with ⟨k, hk⟩
  refine ⟨(Int.ofNat k) * q.num, ?_⟩
  have hqden_ne : (q.den : ℝ) ≠ 0 := by
    exact_mod_cast q.den_nz
  have hk_real : (N : ℝ) / (q.den : ℝ) = (k : ℝ) := by
    calc
      (N : ℝ) / (q.den : ℝ) = ((q.den * k : ℕ) : ℝ) / (q.den : ℝ) := by simpa [hk]
      _ = ((q.den : ℝ) * (k : ℝ)) / (q.den : ℝ) := by norm_num
      _ = (k : ℝ) := by field_simp [hqden_ne]
  calc
    ((N : ℝ) * (q : ℝ))
        = (N : ℝ) * ((q.num : ℝ) / (q.den : ℝ)) := by simp [Rat.cast_def]
    _ = ((N : ℝ) / (q.den : ℝ)) * (q.num : ℝ) := by ring_nf
    _ = (k : ℝ) * (q.num : ℝ) := by rw [hk_real]
    _ = (((Int.ofNat k) * q.num : ℤ) : ℝ) := by norm_num
