/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.ExplicitBounds.PrimeError
import ReasLib.Analysis.SpecialFunctions.Logarithm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime-counting errors on the initial interval

A partition into intervals with endpoints of the form 2ᵃ 3ᵇ 5ᶜ uses three
logarithms for the entire computation. The endpoint tangents control the
logarithmic integral. Prime counts are computed at the same endpoints.
-/

namespace FKS2.PrimeCounting

open Real Set

/-- A positive integer with a factorization supported on 2, 3 and 5. -/
structure Knot where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Knot

def value (p : Knot) : ℕ := 2^p.a * 3^p.b * 5^p.c

def lower (p : Knot) : ℚ :=
  1 / (p.a * 0.693148 + p.b * 1.098613 + p.c * 1.609438)

def upper (p : Knot) : ℚ :=
  1 / (p.a * 0.693147 + p.b * 1.098612 + p.c * 1.609437)

theorem bounds (p : Knot) (hp : 1 < (p.value : ℝ)) :
    1 / log p.value ∈ Icc (p.lower : ℝ) p.upper := by
  have hl : log p.value = p.a * log 2 + p.b * log 3 + p.c * log 5 := by
    unfold value
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow]
  have ha := Nat.cast_nonneg (α := ℝ) p.a
  have hb := Nat.cast_nonneg (α := ℝ) p.b
  have hc := Nat.cast_nonneg (α := ℝ) p.c
  unfold lower upper
  push_cast
  constructor
  · apply one_div_le_one_div_of_le (log_pos hp)
    rw [hl]
    gcongr
    · linarith only [log_two_lt_d9]
    · linarith only [log_three_lt_d9]
    · linarith only [log_five_lt_d9]
  · apply one_div_le_one_div_of_le
    · have hp' := log_pos hp
      rw [hl] at hp'
      by_contra! h
      linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le ha,
        mul_le_mul_of_nonneg_left log_three_lt_d9.le hb,
        mul_le_mul_of_nonneg_left log_five_lt_d9.le hc]
    · rw [hl]
      gcongr
      · linarith only [log_two_gt_d9]
      · linarith only [log_three_gt_d9]
      · linarith only [log_five_gt_d9]

/-- A right endpoint advances both integral bounds. For the denominator,
take the better of the minimum at e and the local endpoint estimate. -/
def check (ρ : ℚ) (last : ℕ) : Knot → ℚ → ℚ → List Knot → Bool
  | a, _, _, [] => decide (a.value = last)
  | a, l, u, b :: rest =>
    let d := (b.value : ℚ) - a.value
    let cap := ρ * max 2.7 (a.value * b.lower)
    let u' := u + d * a.upper
    decide (a.value ≤ b.value) &&
    decide (u' - Nat.primeCounting a.value ≤ cap) &&
    decide ((Nat.primeCounting b.value : ℚ) - l ≤ cap) &&
    check ρ last b (l + d * b.lower) u' rest

private theorem local_bound {a b : Knot} {ρ l u : ℝ}
    (hρ : 0 ≤ ρ) (ha : 1 < (a.value : ℝ))
    (hau : Li a.value ≤ u) (hal : l ≤ Li a.value)
    (hlo : u + ((b.value : ℝ) - a.value) * a.upper - Nat.primeCounting a.value ≤
      ρ * max 2.7 ((a.value : ℝ) * b.lower))
    (hhi : (Nat.primeCounting b.value : ℝ) - l ≤ ρ * max 2.7 ((a.value : ℝ) * b.lower))
    {x : ℝ} (hx : x ∈ Icc (a.value : ℝ) b.value) : Eπ x ≤ ρ := by
  have hax := ha.trans_le hx.1
  have hxp := zero_lt_one.trans hax
  have ha' := a.bounds ha
  have hb' := b.bounds (hax.trans_le hx.2)
  have hlog := log_pos hax
  have hmin : max 2.7 ((a.value : ℝ) * b.lower) ≤ x / log x := by
    apply max_le
    · refine le_trans (le_trans (by norm_num) exp_one_gt_d9.le) ?_
      rw [le_div_iff₀ hlog, mul_comm]
      exact (le_div_iff₀ (exp_pos _)).mp (log_le_div_exp_one hxp)
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg
        hx.1 (hb'.1.trans (one_div_le_one_div_of_le hlog (log_le_log hxp hx.2)))
        (Nat.cast_nonneg _) (one_div_nonneg.mpr hlog.le)
  have hpi : pi x ∈ Icc (Nat.primeCounting a.value : ℝ) (Nat.primeCounting b.value) := by
    exact ⟨Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.le_floor hx.1)),
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_le_of_le hx.2))⟩
  have hLi : Li x ≤ u + ((b.value : ℝ) - a.value) * a.upper := by
    have hL := (Li.sub_mem_Icc ha hx.1).2
    have hM := mul_le_mul (sub_le_sub hx.2 (le_refl (a.value : ℝ))) ha'.2
      (one_div_nonneg.mpr (log_pos ha).le) (sub_nonneg.mpr (hx.1.trans hx.2))
    linarith
  have hLi' := hal.trans (Li.strictMonoOn.monotoneOn ha hax hx.1)
  rw [Eπ, div_le_iff₀ (div_pos hxp hlog)]
  refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (mul_le_mul_of_nonneg_left hmin hρ)
  · linarith only [hpi.1, hLi, hlo]
  · linarith only [hpi.2, hLi', hhi]

theorem Eπ_le_of_check {a : Knot} {ρ l u : ℚ} {last : ℕ} {points : List Knot}
    (h : check ρ last a l u points = true) (hρ : 0 ≤ ρ)
    (ha : 1 < (a.value : ℝ)) (ht : a.value < last) (hLi : Li a.value ∈ Icc (l : ℝ) u)
    {x : ℝ} (hx : x ∈ Icc (a.value : ℝ) last) : Eπ x ≤ ρ := by
  induction points generalizing a l u with
  | nil => simp [check, ht.ne] at h
  | cons b rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hab, hlo⟩, hhi⟩, h⟩ := h
    rcases le_or_gt x (b.value : ℝ) with hb | hb
    · refine local_bound (a := a) (b := b) (by exact_mod_cast hρ) ha hLi.2 hLi.1
        ?_ ?_ ⟨hx.1, hb⟩
      · simpa using (Rat.cast_le (K := ℝ)).mpr hlo
      · simpa using (Rat.cast_le (K := ℝ)).mpr hhi
    have hab' : (a.value : ℝ) ≤ b.value := by exact_mod_cast hab
    have hb' := ha.trans_le hab'
    have hlast : b.value < last := by exact_mod_cast hb.trans_le hx.2
    refine ih h hb' hlast ?_ ⟨hb.le, hx.2⟩
    push_cast
    obtain ⟨hl, hu⟩ := Li.sub_mem_Icc ha hab'
    have d := sub_nonneg.mpr hab'
    constructor
    · linarith only [hLi.1, hl, mul_le_mul_of_nonneg_left (b.bounds hb').1 d]
    · linarith only [hLi.2, hu, mul_le_mul_of_nonneg_left (a.bounds ha).2 d]

end Knot

/-- A single rational estimate over [2,64]. The knots are
2, 3, 4, 6, 8, 10, 12, 15, 18, 24, 30, 40, 50, 64. -/
theorem Eπ_le_three_quarters {x : ℝ} (hx : x ∈ Icc 2 64) : Eπ x ≤ 3 / 4 := by
  let a : Knot := ⟨1,0,0⟩
  let points : List Knot := [⟨0,1,0⟩, ⟨2,0,0⟩, ⟨1,1,0⟩, ⟨3,0,0⟩, ⟨1,0,1⟩,
    ⟨2,1,0⟩, ⟨0,1,1⟩, ⟨1,2,0⟩, ⟨3,1,0⟩, ⟨1,1,1⟩, ⟨3,0,1⟩, ⟨1,0,2⟩, ⟨6,0,0⟩]
  have h : Knot.check (3 / 4) 64 a 0 0 points = true := by decide +kernel
  have hx' : x ∈ Icc (a.value : ℝ) ((64 : ℕ) : ℝ) := by simpa [a, Knot.value]
  simpa using Knot.Eπ_le_of_check h (by norm_num) (by norm_num [a, Knot.value])
    (by decide) (by simp [a, Knot.value, Li]) hx'

private theorem initial {x : ℝ} (hx : x ∈ Icc (exp 1) (exp 4)) : Eπ x ≤ 3 / 4 := by
  apply Eπ_le_three_quarters
  refine ⟨exp_one_gt_two.le.trans hx.1, hx.2.trans ?_⟩
  rw [← le_log_iff_exp_le (by norm_num : (0 : ℝ) < 64), show (64 : ℝ) = 2^6 by norm_num,
    log_pow]
  norm_num
  linarith only [log_two_gt_d9]

/-- The first floor bound of Corollary 24 holds with any coefficient at least 3/2. -/
theorem Eπ_le_log_mul_rpow {x A : ℝ} (hx : x ∈ Icc (exp 1) (exp 4)) (hA : 3 / 2 ≤ A) :
    Eπ x ≤ A * log x * x ^ (-(1 : ℝ) / 2) := by
  have hx' := (exp_pos _).trans_le hx.1
  have hlo := (le_log_iff_exp_le hx').mpr hx.1
  have hhi := (log_le_iff_le_exp hx').mpr hx.2
  have ht : exp (1 / 2) ≤ 2 := by
    rw [← le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    linarith only [log_two_gt_d9]
  have hu : exp 2 ≤ 8 := by
    rw [← le_log_iff_exp_le (by norm_num : (0 : ℝ) < 8), show (8 : ℝ) = 2^3 by norm_num,
      log_pow]
    norm_num
    linarith only [log_two_gt_d9]
  let a := (4 - log x)/3
  let b := (log x - 1)/3
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hhi) (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have h := convexOn_exp.2 (mem_univ (1/2)) (mem_univ 2) ha hb (by unfold a b; ring)
  simp only [smul_eq_mul] at h
  rw [show a*(1/2) + b*2 = log x / 2 by unfold a b; ring] at h
  have h₁ := h.trans (add_le_add (mul_le_mul_of_nonneg_left ht ha)
    (mul_le_mul_of_nonneg_left hu hb))
  refine (initial hx).trans ?_
  rw [rpow_def_of_pos hx', show log x * (-1/2) = -(log x/2) by ring, exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  unfold a b at h₁
  linarith only [h₁, mul_le_mul_of_nonneg_right hA (zero_le_one.trans hlo)]

/-- One estimate covers both power-only rows, including the exponents
-1/50 and -1/100, on the larger interval ending at exp 4. -/
theorem Eπ_le_rpow {x β : ℝ} (hx : x ∈ Icc (exp 1) (exp 4)) (hβ : -1 / 16 ≤ β) :
    Eπ x ≤ x ^ β := by
  have hx' := (exp_pos _).trans_le hx.1
  have hlo := (le_log_iff_exp_le hx').mpr hx.1
  have hhi := (log_le_iff_le_exp hx').mpr hx.2
  rw [rpow_def_of_pos hx']
  refine (initial hx).trans (le_trans ?_ (add_one_le_exp _))
  linarith only [hhi, mul_le_mul_of_nonneg_left hβ (zero_le_one.trans hlo)]

end FKS2.PrimeCounting
