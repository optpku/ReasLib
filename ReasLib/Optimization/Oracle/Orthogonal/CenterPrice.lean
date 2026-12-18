/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Orthogonal.CenterHistory
public import ReasLib.Optimization.Oracle.Orthogonal.Dimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From seven pinned centers to a full logarithmic lower bound

The first seven blocks give a total of 28 extra queries compared with
the steady cost n - 7. These pay for the constant term in the logarithm.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Orthogonal

open scoped RealInnerProductSpace


open Centers

variable {ι : Type*} [Fintype ι] {S : Type*} {R M ε : ℝ} {n d T : ℕ}

theorem Accurate.center_cost (a : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 7 < Fintype.card ι) (he : 0 < ε)
    (ht : T < capacity 7 (Fintype.card ι) (d+1)) (h : Accurate a R M ε T) :
    M*R ≤ ε * Real.sqrt (Fintype.card ι) * (p d * rad d) := by
  have hs : 0 < rad d := mul_pos (by norm_num) (s_pos _)
  have hp := Accurate.of_histories a hr hm (by omega) (show 0 < 1 by decide)
    (p_pos d) hs h (gain := 1)
  rw [Nat.cast_one, Real.sqrt_one, mul_one, mul_one] at hp
  apply hp
  intro y
  obtain ⟨f,z,hf,hz,hl,hy⟩ := Trace.history hn y (Trace.empty _ d) le_rfl
    (T := T) (by simpa [capacity] using ht)
  refine ⟨f,z,hf.convex,hf.lip,?_,hl,hy⟩
  intro i
  rw [div_one, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le z i).trans (Trace.full (hz 8 le_rfl))

theorem Accurate.center_price (a : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 7 < Fintype.card ι) (he : 0 < ε)
    (ht : T < capacity 7 (Fintype.card ι) (d+1)) (h : Accurate a R M ε T) :
    M*R ≤ ε * Real.sqrt (Fintype.card ι) * ((9/4 * 1.4152) * (1600/729 : ℝ)^d) := by
  exact (Accurate.center_cost a hr hm hn he ht h).trans
    (mul_le_mul_of_nonneg_left (cost d) (by positivity))

theorem Accurate.center_price_refined (a : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (hn : 7 < Fintype.card ι) (he : 0 < ε) (hd : 6 ≤ d)
    (ht : T < capacity 7 (Fintype.card ι) (d+1)) (h : Accurate a R M ε T) :
    M*R ≤ ε * Real.sqrt (Fintype.card ι) *
      ((0.97 * 1.41606) * (10000000000/4561516521 : ℝ)^d) := by
  exact (Accurate.center_cost a hr hm hn he ht h).trans
    (mul_le_mul_of_nonneg_left (short_cost d hd) (by positivity))

private theorem log_centers : Real.log (1600/729) ≤ 0.787 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.787) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem log_shift {x : ℝ} (hx : 0 < x) :
    Real.log (Real.sqrt x * (9/4 * 1.4152) / (8*1)) ≤ 0.872 + (x-36)/72 := by
  have h : Real.log (6 * (9/4 * 1.4152) / (8*1)) ≤ 0.872 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.872) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show Real.sqrt x * (9/4 * 1.4152) / (8*1) =
      (Real.sqrt x / 6) * (6 * (9/4 * 1.4152) / (8*1)) by ring,
    Real.log_mul (by positivity) (by positivity)]
  linarith only [h, Real.log_le_sub_one_of_pos
    (show 0 < Real.sqrt x / 6 by positivity), sq_nonneg (Real.sqrt x - 6),
    Real.sq_sqrt hx.le]

theorem capacity_seven (hn : 7 < n) (hj : 7 ≤ d) :
    capacity 7 n d = d * (n-7) + 28 := by
  induction d, hj using Nat.le_induction with
  | base =>
    have h := capacity_early hn (show 7 ≤ 7+1 by omega)
    omega
  | succ d hd ih =>
    rw [capacity, ih, Nat.min_eq_left hd, Nat.succ_mul]
    omega

private theorem seven_time (hn : 33 ≤ n) (hu : n ≤ 48) (hd : 7 ≤ d)
    (ht : capacity 7 n d ≤ T) :
    (n:ℝ) * (0.872 + ((n:ℝ)-36)/72 + d*0.787) ≤ T := by
  rw [capacity_seven (by omega) hd] at ht
  have ha : (d:ℝ)*(n-7:ℝ)+28 ≤ T := by
    rw [← Nat.cast_ofNat (n := 7), ← Nat.cast_sub (by omega : 7 ≤ n)]
    exact_mod_cast ht
  have h : (33:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (n:ℝ) ≤ 48 := by exact_mod_cast hu
  have hj : (7:ℝ) ≤ d := by exact_mod_cast hd
  have hx := mul_nonneg (sub_nonneg.mpr hj) (show 0 ≤ (0.213:ℝ)*n-7 by linarith)
  linarith only [hx,ha,h',mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

theorem Accurate.from_thirty_three (a : Protocol ι S) (hr : 0 < R) (hm : 0 < M)
    (he : 0 < ε) (h : Accurate a R M ε T) (hn : 33 ≤ Fintype.card ι) :
    (Fintype.card ι : ℝ) * Real.log (M*R/(8*ε)) ≤ T := by
  by_cases hb : 49 ≤ Fintype.card ι
  · exact Accurate.large_dimension a hr hm he h hb
  have hn₀ : 7 < Fintype.card ι := by omega
  have hpos : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast (show 0 < Fintype.card ι by omega)
  obtain ⟨d,hl,hu⟩ := capacity_count hn₀ T
  by_cases hj : 7 ≤ d
  · have hp := Accurate.center_price a hr hm hn₀ he hu h
    have hv := log_price (a := 1) (g := 1) hm hr he zero_lt_one zero_lt_one (by norm_num)
      (by norm_num) (Real.sqrt_pos.mpr hpos) (le_of_eq (mul_one _).symm)
      (by simpa only [mul_one] using hp) (log_shift hpos) log_centers (d := d)
    exact (mul_le_mul_of_nonneg_left hv hpos.le).trans (seven_time hn (by omega) hj hl)
  have hmono : StrictMono (capacity 7 (Fintype.card ι)) :=
    strictMono_nat_of_lt_succ fun j => (capacity_next hn₀ j).1
  have ht : T < 7 * Fintype.card ι := by
    have hh := hu.trans_le (hmono.monotone (show d+1 ≤ 7 by omega))
    rw [capacity_seven hn₀ le_rfl] at hh
    omega
  have ht' : (T:ℝ) < 7 * Fintype.card ι := by exact_mod_cast ht
  have h₃ : (33:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have hh := Accurate.quadratic a hr hm he h
  rcases le_total (Real.log (M*R/(8*ε))) (max 4 (0.42*(Fintype.card ι:ℝ))) with hv|hv
  · rwa [min_eq_right hv] at hh
  rw [min_eq_left hv] at hh
  have hv' : (7:ℝ) ≤ max 4 (0.42*(Fintype.card ι:ℝ)) := le_max_of_le_right (by linarith)
  linarith only [hh, ht', mul_le_mul_of_nonneg_left hv' hpos.le]

end ValueAdversary.Orthogonal
