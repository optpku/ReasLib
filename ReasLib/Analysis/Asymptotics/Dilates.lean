/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sums of dilates of a sublinear function

Summable nonnegative dilation factors preserve a sublinear estimate under
a linear majorant. For factors `1 / n` one instead obtains a bound on partial
sums relative to `x log x`, from the harmonic sum estimate.
-/

public section

open Filter Finset Real
open scoped Topology

namespace Asymptotics

/-- A summable family of nonnegative dilations preserves a sublinear estimate.
The linear majorant is only used on the nonnegative half-line. -/
theorem IsLittleO.tsum_dilates {ι : Type*} {f : ℝ → ℝ} {C : ℝ} {a : ι → ℝ}
    (hf : f =o[atTop] id) (hb : ∀ y, 0 ≤ y → |f y| ≤ C * y)
    (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    (fun x ↦ ∑' i, f (x * a i)) =o[atTop] id := by
  apply (isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop 0] with x hx
                                      using fun h ↦ (hx.ne' h).elim)).mpr
  let F (x : ℝ) i := f (x * a i) / x
  have ht (i : ι) : Tendsto (F · i) atTop (𝓝 0) := by
    rcases (ha i).eq_or_lt with he | hp
    · have hf₀ : f 0 = 0 := by simpa using hb 0 le_rfl
      simp [F, ← he, hf₀]
    have h := (hf.tendsto_div_nhds_zero.comp (tendsto_id.atTop_mul_const hp)).mul_const (a i)
    simpa only [F, Function.comp_apply, id, div_mul_eq_div_div, div_mul_cancel₀ _ hp.ne',
      zero_mul] using h
  have hdom : ∀ᶠ x in atTop, ∀ i, ‖F x i‖ ≤ C * a i := by
    filter_upwards [eventually_gt_atTop 0] with x hx i
    unfold F
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    exact (hb _ (mul_nonneg hx.le (ha i))).trans_eq (by ring)
  have h := tendsto_tsum_of_dominated_convergence (f := F) (g := fun _ ↦ 0)
    (hs.mul_left C) ht hdom
  simpa only [F, tsum_div_const, tsum_zero, id] using h

/-- Partial sums with reciprocal dilations incur a logarithmic factor. A bound
on each compact subinterval of `[1, ∞)` suffices, even for discontinuous `f`. -/
theorem IsLittleO.sum_norm_div_natCast {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : f =o[atTop] id)
    (hl : ∀ A, 1 ≤ A → ∃ C, ∀ y ∈ Set.Icc 1 A, ‖f y‖ ≤ C) :
    (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, ‖f (x / n)‖) =o[atTop] fun x ↦ x * log x := by
  refine IsLittleO.of_bound fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hf.def (half_pos hε))
  obtain ⟨C, hC⟩ := hl (max 1 A) (le_max_left _ _)
  have hC₀ := (norm_nonneg _).trans (hC 1 ⟨le_rfl, le_max_left _ _⟩)
  have hm (y : ℝ) (hy : 1 ≤ y) : ‖f y‖ ≤ ε / 2 * y + C := by
    rcases le_total A y with h | h
    · have he : ‖f y‖ ≤ ε / 2 * y := by
        simpa only [id, Real.norm_of_nonneg (zero_le_one.trans hy)] using hA y h
      exact he.trans (le_add_of_nonneg_right hC₀)
    exact (hC y ⟨hy, h.trans (le_max_right _ _)⟩).trans (le_add_of_nonneg_left (by positivity))
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually
    (eventually_ge_atTop ((ε / 2 + C) / (ε / 2)))] with x hx hlog
  have hx₀ := zero_le_one.trans hx
  have hh : ∑ k ∈ Icc 1 ⌊x⌋₊, (k : ℝ)⁻¹ ≤ 1 + log x := by
    simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log x hx
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (mul_nonneg hx₀ (log_nonneg hx))]
  calc
    _ ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, (ε / 2 * x * (k : ℝ)⁻¹ + C) := by
      refine sum_le_sum fun k hk ↦ ?_
      obtain ⟨hk₀, hkx⟩ := mem_Icc.mp hk
      rw [mul_assoc, ← div_eq_mul_inv]
      exact hm _ ((one_le_div (Nat.cast_pos.mpr hk₀)).mpr ((Nat.le_floor_iff hx₀).mp hkx))
    _ = ε / 2 * x * (∑ k ∈ Icc 1 ⌊x⌋₊, (k : ℝ)⁻¹) + ⌊x⌋₊ * C := by
      simp [sum_add_distrib, ← mul_sum]
    _ ≤ ε / 2 * x * (1 + log x) + x * C := by gcongr; exact Nat.floor_le hx₀
    _ ≤ ε * (x * log x) := by
      have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ (half_pos hε)).mp hlog) hx₀
      linarith only [h]

/-- Convert the closed summatory convention to the range convention.
The lower endpoint and the moving upper endpoint are treated separately. -/
theorem IsLittleO.sum_range_floor_of_sum_Ioc {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {u : ℕ → E} {g : ℝ → F}
    (hs : (fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, u n) =o[atTop] g)
    (h₀ : (fun _ : ℝ ↦ u 0) =o[atTop] g)
    (hn : (fun x : ℝ ↦ u ⌊x⌋₊) =o[atTop] g) :
    (fun x : ℝ ↦ ∑ n ∈ range ⌊x⌋₊, u n) =o[atTop] g := by
  refine ((h₀.add hs).sub hn).congr (fun x ↦ ?_) (fun _ ↦ rfl)
  rw [add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    ← Ico_add_one_right_eq_Icc, ← range_eq_Ico, Finset.sum_range_succ, add_sub_cancel_right]

/-- The reciprocal of a shifted logarithm telescopes over the integer cells.
The bound is uniform in `x` and the shift may be any real number at least two. -/
theorem _root_.Real.sum_div_natCast_div_add_log_sq_le {x a : ℝ} (hx : 1 ≤ x) (ha : 2 ≤ a) :
    ∑ k ∈ Icc 1 ⌊x⌋₊, x / k / (a + log (x / k)) ^ 2 ≤ x / a := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have ha₀ : 0 < a := by linarith
  let F (n : ℕ) := if n = 0 then 0 else x / (a + log (x / n))
  have hcell {y b d : ℝ} (hy : 0 < y) (hb : 2 ≤ b) (hd : 2 / (2 * y + 1) ≤ d) :
      x / (y + 1) / b ^ 2 ≤ x / b - x / (b + d) := by
    have hb₀ : 0 < b := by linarith
    have hd₀ : 0 < d := lt_of_lt_of_le (by positivity) hd
    have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hd) hb₀.le
    have h₂ := mul_le_mul_of_nonneg_right hb hd₀.le
    have h₃ : b + d ≤ d * (y + 1) * b := by linarith only [h₁, h₂]
    field_simp
    linarith only [h₃]
  have he (n : ℕ) (hn : n < ⌊x⌋₊) :
      x / ((n : ℝ) + 1) / (a + log (x / (n + 1))) ^ 2 ≤ F (n + 1) - F n := by
    have hnx : (n : ℝ) + 1 ≤ x := by
      simpa only [Nat.cast_succ] using (Nat.le_floor_iff hx₀.le).mp (Nat.succ_le_iff.mpr hn)
    have hb : 2 ≤ a + log (x / (n + 1)) :=
      ha.trans (le_add_of_nonneg_right (log_nonneg ((one_le_div (by positivity)).mpr hnx)))
    simp only [F, Nat.cast_add, Nat.cast_one, Nat.succ_ne_zero, ite_false]
    rcases n.eq_zero_or_pos with rfl | hn₀
    · simp only [Nat.cast_zero, zero_add, div_one, ite_true, sub_zero] at *
      exact div_le_div_of_nonneg_left hx₀.le (by linarith)
        (le_self_pow₀ (by linarith) (by decide))
    have hn' : 0 < (n : ℝ) := by positivity
    have hd : 2 / (2 * n + 1 : ℝ) ≤ log (1 + (n : ℝ)⁻¹) := by
      convert le_log_one_add_of_nonneg (inv_nonneg.mpr hn'.le) using 1
      field_simp
      ring
    have hlog : a + log (x / n) =
        a + log (x / (n + 1)) + log (1 + (n : ℝ)⁻¹) := by
      rw [add_assoc, ← log_mul (by positivity) (by positivity)]
      congr 2
      field_simp
    rw [ite_eq_right hn₀.ne', hlog]
    exact hcell hn' hb hd
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  calc
    _ ≤ ∑ n ∈ range ⌊x⌋₊, (F (n + 1) - F n) := by
      refine sum_le_sum fun n hn ↦ ?_
      simpa only [Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)] using he n (mem_range.mp hn)
    _ = F ⌊x⌋₊ := by rw [sum_range_sub]; simp [F]
    _ ≤ x / a := by
      have hn := Nat.floor_pos.mpr hx
      rw [show F ⌊x⌋₊ = _ from ite_eq_right hn.ne']
      exact div_le_div_of_nonneg_left hx₀.le ha₀
        (le_add_of_nonneg_right (log_nonneg ((one_le_div (Nat.cast_pos.mpr hn)).mpr
          (Nat.floor_le hx₀.le))))

/-- A saving of two logarithms makes the reciprocal dilates linearly bounded.
No assumption at zero is needed since the sum starts at one and ends at `⌊x⌋`. -/
theorem IsBigO.sum_norm_div_natCast {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : f =O[atTop] fun y ↦ y / (log y) ^ 2)
    (hl : ∀ A, 1 ≤ A → ∃ C, ∀ y ∈ Set.Icc 1 A, ‖f y‖ ≤ C) :
    (fun x : ℝ ↦ ∑ k ∈ Icc 1 ⌊x⌋₊, ‖f (x / k)‖) =O[atTop] id := by
  obtain ⟨C, hC, he⟩ := hf.exists_nonneg
  obtain ⟨A, hA⟩ := eventually_atTop.1
    (he.bound.and (tendsto_log_atTop.eventually (eventually_ge_atTop 2)))
  let L := max 1 A
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨B, hB⟩ := hl L hL
  have hB₀ := (norm_nonneg _).trans (hB 1 ⟨le_rfl, hL⟩)
  let D := max (B * (2 + log L) ^ 2) (4 * C)
  have hD : 0 ≤ D := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC).trans (le_max_right _ _)
  have hm (y : ℝ) (hy : 1 ≤ y) : ‖f y‖ ≤ D * (y / (2 + log y) ^ 2) := by
    have hy₀ := zero_lt_one.trans_le hy
    have hlog := log_nonneg hy
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    rcases le_total y L with h | h
    · have h₁ := hB y ⟨hy, h⟩
      have h₂ := log_le_log hy₀ h
      exact (show ‖f y‖ * (2 + log y) ^ 2 ≤ B * (2 + log L) ^ 2 by gcongr).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_right hD hy))
    obtain ⟨h₁, h₂⟩ := hA y ((le_max_right _ _).trans h)
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀
      (pow_pos (show 0 < log y by linarith) _)] at h₁
    calc
      _ ≤ ‖f y‖ * (2 * log y) ^ 2 := by gcongr; linarith
      _ = 4 * (‖f y‖ * (log y) ^ 2) := by ring
      _ ≤ 4 * (C * y) := by gcongr
      _ ≤ D * y := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hy₀.le
  refine IsBigO.of_bound (D / 2) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx₀ := zero_le_one.trans hx
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _), id, Real.norm_of_nonneg hx₀]
  calc
    _ ≤ ∑ k ∈ Icc 1 ⌊x⌋₊, D * (x / k / (2 + log (x / k)) ^ 2) := by
      refine sum_le_sum fun k hk ↦ hm _ ?_
      exact (one_le_div (Nat.cast_pos.mpr (mem_Icc.mp hk).1)).mpr
        ((Nat.le_floor_iff hx₀).mp (mem_Icc.mp hk).2)
    _ ≤ D * (x / 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_div_natCast_div_add_log_sq_le hx le_rfl) hD
    _ = _ := by ring

end Asymptotics
