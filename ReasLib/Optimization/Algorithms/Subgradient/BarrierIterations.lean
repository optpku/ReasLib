/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Asymptotics.SoftBigO
public import ReasLib.Optimization.Algorithms.Subgradient.BarrierRate
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inverting the relative accuracy rate for barrier subgradients -/

@[expose] public section

open Filter Topology Asymptotics

namespace BarrierSubgradientSchedule

/-- An explicit last index for a target relative log loss `δ`.
Only the square of a logarithm is needed. -/
noncomputable def lastIndex (ν δ : ℝ) : ℕ :=
  let R := ν + (⌈ν / δ ^ 2⌉₊ : ℝ) + 2
  ⌈R * (32 * Real.log R) ^ 2⌉₊

private lemma log_ge_one {R : ℝ} (hR : 3 ≤ R) : 1 ≤ Real.log R := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hR)

private lemma log_term {ν R n : ℝ} (hν : 0 < ν) (hn : 0 < n)
    (hR : 3 ≤ R) (hv : ν ≤ R) (hu : n ≤ R * (32 * Real.log R) ^ 2 + 2) :
    1 + Real.log (2 + 3 / 2 * Real.sqrt (ν * n)) ≤ 8 * Real.log R := by
  have hr : 0 < R := by linarith
  have hr1 : 1 ≤ R := by linarith
  have hr2 : 1 ≤ R ^ 2 := one_le_pow₀ hr1
  have hr3 : 1 ≤ R ^ 3 := one_le_pow₀ hr1
  have hL := log_ge_one hR
  have hl : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hr).trans (by linarith)
  have hb : n ≤ 1026 * R ^ 3 := by
    have hsq := pow_le_pow_left₀ (show 0 ≤ Real.log R by linarith) hl 2
    linarith only [hu, hr3, mul_le_mul_of_nonneg_left hsq hr.le]
  have hx : Real.sqrt (ν * n) ≤ 33 * R ^ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hmul := mul_le_mul hv hb hn.le hr.le
    linarith only [hmul, pow_nonneg hr.le 4]
  have he : 2 + 3 / 2 * Real.sqrt (ν * n) ≤ R ^ 6 := by
    have h4 : (3 : ℝ) ^ 4 ≤ R ^ 4 := by gcongr
    linarith only [hx, hr2, mul_le_mul_of_nonneg_right h4 (sq_nonneg R)]
  have hh := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

/-- The explicit horizon suffices for every positive tolerance. -/
theorem rate_lastIndex_le {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    barrierSubgradientRelativeAccuracyDelta ν (lastIndex ν δ) ≤ δ := by
  let m := ⌈ν / δ ^ 2⌉₊
  let R := ν + (m : ℝ) + 2
  let n := (lastIndex ν δ : ℝ) + 1
  have hm : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by positivity)
  have hh : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR : 3 ≤ R := by dsimp [R]; linarith
  have hr : 0 < R := by linarith
  have hv : ν ≤ R := by dsimp [R]; linarith
  have hL := log_ge_one hR
  have hl : 0 < Real.log R := by linarith
  have h32 : 0 < 32 * Real.log R := by positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hlow : R * (32 * Real.log R) ^ 2 ≤ n :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have hu : n ≤ R * (32 * Real.log R) ^ 2 + 2 := by
    have ht := Nat.ceil_lt_add_one (show 0 ≤ R * (32 * Real.log R) ^ 2 by positivity)
    change (⌈R * (32 * Real.log R) ^ 2⌉₊ : ℝ) + 1 ≤ _
    linarith
  have hrn : R ≤ n := by
    have ht := one_le_pow₀ (show 1 ≤ 32 * Real.log R by linarith) (n := 2)
    exact (le_mul_of_one_le_right hr.le ht).trans hlow
  have hd : ν ≤ R * δ ^ 2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mp
    have ht : ν / δ ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    dsimp [R]
    linarith
  let w := Real.sqrt (ν / n)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hn).mpr (hv.trans hrn))
  have hw2 : w ^ 2 = ν / n := Real.sq_sqrt (by positivity)
  have hwδ : w ≤ δ / (32 * Real.log R) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hn (sq_pos_of_pos h32)]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (32 * Real.log R)),
      mul_le_mul_of_nonneg_right hlow (sq_nonneg δ)]
  have hh' := (le_div_iff₀ h32).mp hwδ
  have hx : 0 ≤ w + ν / n := by positivity
  have hx' : w + ν / n ≤ 2 * w := by nlinarith [mul_le_mul_of_nonneg_left hw1 hw]
  have hlog := log_term hν hn hR hv hu
  change 2 * (w + ν / n) * (1 + Real.log (2 + 3 / 2 * Real.sqrt (ν * n))) ≤ δ
  refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2 * (w + ν / n))).trans ?_
  linarith only [hh', mul_le_mul_of_nonneg_right hx' hl.le]

/-- Complexity in terms of the natural size parameter `⌈ν / δ²⌉`. -/
theorem lastIndex_isSoftBigO {ν : ℝ} (hν : 0 < ν) :
    (fun δ ↦ (lastIndex ν δ : ℝ)) =Õ[fun δ ↦ ⌈ν / δ ^ 2⌉₊; 𝓝[>] (0 : ℝ)]
      (fun δ ↦ ν / δ ^ 2) := by
  refine ⟨2, IsBigO.of_bound 20481 ?_⟩
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < min 1 (Real.sqrt ν) :=
    eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds (lt_min zero_lt_one (Real.sqrt_pos_of_pos hν)))
  filter_upwards [he, eventually_mem_nhdsWithin] with δ hd hδ
  change 0 < δ at hδ
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hd
  let t := ν / δ ^ 2
  let m := (⌈t⌉₊ : ℝ)
  let R := ν + m + 2
  have ht1 : 1 ≤ t := by
    apply (one_le_div (sq_pos_of_pos hδ)).mpr
    nlinarith [Real.sq_sqrt hν.le, Real.sqrt_nonneg ν]
  have ht : ν ≤ t := by
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    exact mul_le_of_le_one_right hν.le (by nlinarith)
  have hm : t ≤ m := Nat.le_ceil _
  have hm' : m < t + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ t)
  have hR : 3 ≤ R := by dsimp [R]; linarith
  have hR' : R ≤ 5 * t := by dsimp [R]; linarith
  have hL := log_ge_one hR
  have hr : 0 < R := by linarith
  have hL' := log_ge_one (show 3 ≤ m + 2 by linarith)
  have hlog : Real.log R ≤ 2 * Real.log (m + 2) := by
    have hh : R ≤ (m + 2)^2 := by dsimp [R]; nlinarith [sq_nonneg m]
    have hl := Real.log_le_log hr hh
    rw [Real.log_pow] at hl
    norm_num at hl
    exact hl
  have hbig : R * (32 * Real.log R) ^ 2 ≤
      5 * t * (32 * (2 * Real.log (m + 2))) ^ 2 := by
    have := show 0 ≤ Real.log R by linarith
    gcongr
  have hc := Nat.ceil_lt_add_one (show 0 ≤ R * (32 * Real.log R) ^ 2 by positivity)
  have hts : 1 ≤ Real.log (m + 2) ^ 2 * t := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hL') ht1
  change ‖(⌈R * (32 * Real.log R) ^ 2⌉₊ : ℝ)‖ ≤
    20481 * ‖Real.log (m + 2) ^ 2 * t‖
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hts)]
  linarith only [hbig, hc, hts]

end BarrierSubgradientSchedule
