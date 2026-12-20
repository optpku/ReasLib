/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Finset.Prod

public import Mathlib.Order.Interval.Finset.Nat

public import Mathlib.Data.Rat.Cast.Order

public import Mathlib.Tactic.NormNum

public import Mathlib.RingTheory.Localization.Rat

/-!
# Reduced denominators of rational numbers

A rational number is an integer exactly when its reduced denominator is one.
Multiplying a rational by any natural multiple of its denominator also gives
an integer, with the equality stated after casting to the reals.

For a fixed bound on the reduced denominator, there are only finitely many
rationals in the closed unit interval. Their numerators lie between zero and
their denominators, so bounded pairs of integers suffice to enumerate them.
The same finiteness result holds for their images in the real unit interval.
-/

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

open scoped Rat

/-- Rational numbers in the closed unit interval with denominator at most a fixed natural number form a finite set. -/
lemma Rat.finite_Icc_zero_one_den_le (K : ℕ) :
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}.Finite := by
  classical
  let S : Set ℚ :=
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}
  let D := Finset.Icc 1 K
  let M := Finset.range (K + 1)
  let T :
      Finset ℚ :=
    (D.product M).image fun p : ℕ × ℕ => (p.2 : ℚ) / (p.1 : ℚ)
  have hsubset :
      S ⊆ (T : Set ℚ) := by
    intro q hq
    rcases hq with ⟨hqIcc, hden_le⟩
    have hden_pos : 1 ≤ q.den := Nat.succ_le_of_lt (Rat.den_pos q)
    have hden_mem : q.den ∈ D := Finset.mem_Icc.mpr ⟨hden_pos, hden_le⟩
    have hq0 : 0 ≤ q := hqIcc.1
    have hq1 : q ≤ 1 := hqIcc.2
    have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    set m : ℕ := q.num.toNat
    have hm_int : (m : ℤ) = q.num :=
      Int.toNat_of_nonneg hnum_nonneg
    have hx_divInt := q.num_divInt_den
    have hx_mInt : ((m : ℤ) /. q.den) = q := by
      convert hx_divInt using 1
      · simp [hm_int]
    have hx_cast :
        ((m : ℚ) / q.den) = ((m : ℤ) /. q.den) := by
      simpa using (Rat.natCast_div_eq_divInt m q.den)
    have hq_eq' :
        ((m : ℚ) / q.den) = q := by
      simpa [hx_cast] using hx_mInt
    have hq_eq : q = (m : ℚ) / q.den := hq_eq'.symm
    have hm_le_den : m ≤ q.den := by
      have hfrac_le : (m : ℚ) / q.den ≤ (1 : ℚ) := by
        have := hq_eq ▸ hq1
        simpa using this
      have hden_pos' :
          (0 : ℚ) < q.den := by
        exact_mod_cast (Rat.den_pos q)
      have hm_le_rat :
          (m : ℚ) ≤ q.den := by
        have := (div_le_iff₀ hden_pos').mp hfrac_le
        simpa using this
      have hm_le_int :
          (m : ℤ) ≤ (q.den : ℤ) := by
        exact_mod_cast hm_le_rat
      exact_mod_cast hm_le_int
    have hm_le_K : m ≤ K := hm_le_den.trans hden_le
    have hm_mem : m ∈ M := by
      have : m < K + 1 := Nat.lt_succ_of_le hm_le_K
      simpa [M, Finset.mem_range] using this
    have : q ∈ T := by
      refine Finset.mem_image.mpr ?_
      refine ⟨⟨q.den, m⟩, ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hden_mem, hm_mem⟩
      · simpa using hq_eq'
    exact this
  have hSfinite : S.Finite :=
    (T.finite_toSet.subset hsubset)
  simpa [S] using hSfinite

/-- Real numbers in the closed unit interval represented by rationals with bounded denominator form a finite set. -/
lemma Real.finite_Icc_zero_one_rat_den_le (K : ℕ) :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}.Finite := by
  classical
  let S : Set ℚ :=
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}
  have hSfinite : S.Finite := by
    simpa [S] using Rat.finite_Icc_zero_one_den_le K
  have hset :
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
          ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K} =
        (fun q : ℚ => (q : ℝ)) '' S := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxIcc, q, hqx, hden⟩
      have hx0' : ((0 : ℚ) : ℝ) ≤ (q : ℝ) := by
        simpa [hqx.symm] using hxIcc.1
      have hx1' : (q : ℝ) ≤ ((1 : ℚ) : ℝ) := by
        simpa [hqx.symm] using hxIcc.2
      have hq_nonneg : 0 ≤ q := by
        simpa using (Rat.cast_le (K := ℝ)).1 hx0'
      have hq_le_one : q ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).1 hx1'
      have hqIcc : q ∈ Set.Icc (0 : ℚ) 1 := ⟨hq_nonneg, hq_le_one⟩
      refine ⟨q, ⟨hqIcc, hden⟩, ?_⟩
      exact hqx
    · intro hx
      rcases hx with ⟨q, hqS, hx⟩
      rcases hqS with ⟨hqIcc, hden⟩
      have hxIcc :
          (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        have hx0 : 0 ≤ (q : ℝ) := by
          exact_mod_cast hqIcc.1
        have hx1 : (q : ℝ) ≤ 1 := by
          exact_mod_cast hqIcc.2
        exact ⟨hx0, hx1⟩
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
        convert hxIcc using 1
        simp [hx]
      refine ⟨hx_mem, ⟨q, hx, hden⟩⟩
  have himage :
      ((fun q : ℚ => (q : ℝ)) '' S).Finite :=
    hSfinite.image _
  exact hset ▸ himage

/-- A rational number is an integer exactly when its reduced denominator is `1`. -/
theorem Rat.isLocalizationIsInteger_iff_den_eq_one (q : ℚ) :
    IsLocalization.IsInteger ℤ q ↔ q.den = 1 := by
  rw [Rat.isLocalizationIsInteger_iff, Rat.den_eq_one_iff]
  constructor
  · rintro ⟨z, rfl⟩
    simp
  · intro hq
    exact ⟨q.num, hq⟩
