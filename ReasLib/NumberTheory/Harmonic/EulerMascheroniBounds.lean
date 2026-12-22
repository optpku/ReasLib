/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Real.InvSucc
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Complex.ExponentialBounds
public import ReasLib.Analysis.Calculus.DerivativeSign

/-!
# Corrected harmonic sums and Euler's constant

In the variable x = 1 / (n + 1), each successive correction to the harmonic
sum has a one-step error whose derivative factors into positive terms. This
gives strict bounds on both sides with gap 1 / (120 (n + 1)^4).
-/

@[expose] public section

open Filter Topology Set

noncomputable section

namespace Real

namespace EulerMaclaurin

private def err₁ (x : ℝ) : ℝ := (x + x / (1 + x)) / 2 - log (1 + x)
private def err₂ (x : ℝ) : ℝ := (x ^ 2 - (x / (1 + x)) ^ 2) / 12 - err₁ x
private def err₃ (x : ℝ) : ℝ := (x ^ 4 - (x / (1 + x)) ^ 4) / 120 - err₂ x

private theorem deriv_err₁ (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt err₁ (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
  have h := hasDerivAt_id' x
  have ha := h.const_add 1
  have hn : 1 + x ≠ 0 := by positivity
  convert! ((h.add (h.div ha hn)).div_const 2).sub (ha.log hn) using 1
  field_simp
  ring

private theorem deriv_err₂ (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt err₂ (x ^ 4 / (6 * (1 + x) ^ 3)) x := by
  have h := hasDerivAt_id' x
  have hn : 1 + x ≠ 0 := by positivity
  convert! (((h.pow 2).sub ((h.div (h.const_add 1) hn).pow 2)).div_const 12).sub
    (deriv_err₁ x hx) using 1
  simp only [Pi.div_apply, div_pow]
  field_simp
  ring

private theorem deriv_err₃ (x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt err₃ (x ^ 6 * (x ^ 2 + 5 * x + 5) / (30 * (1 + x) ^ 5)) x := by
  have h := hasDerivAt_id' x
  have hn : 1 + x ≠ 0 := by positivity
  convert! (((h.pow 4).sub ((h.div (h.const_add 1) hn).pow 4)).div_const 120).sub
    (deriv_err₂ x hx) using 1
  simp only [Pi.div_apply, div_pow]
  field_simp
  ring

def first (n : ℕ) : ℝ := eulerMascheroniSeq n + Real.invSucc n / 2

def upper (n : ℕ) : ℝ := first n + Real.invSucc n ^ 2 / 12

def lower (n : ℕ) : ℝ := upper n - Real.invSucc n ^ 4 / 120

private theorem r_succ (n : ℕ) : Real.invSucc (n + 1) = Real.invSucc n / (1 + Real.invSucc n) := by
  unfold Real.invSucc
  push_cast
  field_simp

private theorem first_step (n : ℕ) : first (n + 1) - first n = err₁ (Real.invSucc n) := by
  unfold first err₁
  rw [r_succ]
  simp only [eulerMascheroniSeq, harmonic_succ]
  push_cast
  rw [show 1 + Real.invSucc n = ((n : ℝ) + 1 + 1) / (n + 1) by unfold Real.invSucc; field_simp,
    log_div (by positivity) (by positivity)]
  simp only [Real.invSucc, one_div]
  ring

private theorem upper_step (n : ℕ) : upper n - upper (n + 1) = err₂ (Real.invSucc n) := by
  unfold upper err₂
  rw [← first_step, r_succ]
  ring

private theorem lower_step (n : ℕ) : lower (n + 1) - lower n = err₃ (Real.invSucc n) := by
  unfold lower err₃
  rw [← upper_step, r_succ]
  ring

theorem strictMono_first : StrictMono first := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [← sub_pos, first_step]
  exact pos_of_pos_deriv (Real.invSucc_pos n) (by simp [err₁])
    (fun x hx ↦ deriv_err₁ x hx.1) (fun x hx ↦ by have := hx.1; positivity)

theorem strictAnti_upper : StrictAnti upper := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [← sub_pos, upper_step]
  exact pos_of_pos_deriv (Real.invSucc_pos n) (by simp [err₂, err₁])
    (fun x hx ↦ deriv_err₂ x hx.1) (fun x hx ↦ by have := hx.1; positivity)

theorem strictMono_lower : StrictMono lower := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [← sub_pos, lower_step]
  exact pos_of_pos_deriv (Real.invSucc_pos n) (by simp [err₃, err₂, err₁])
    (fun x hx ↦ deriv_err₃ x hx.1) (fun x hx ↦ by have := hx.1; positivity)

theorem tendsto_first : Tendsto first atTop (𝓝 eulerMascheroniConstant) := by
  unfold first
  have hscale : Tendsto Real.invSucc atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [zero_div, add_zero] using tendsto_eulerMascheroniSeq.add (hscale.div_const 2)

theorem tendsto_upper : Tendsto upper atTop (𝓝 eulerMascheroniConstant) := by
  unfold upper
  have hscale : Tendsto Real.invSucc atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_first.add ((hscale.pow 2).div_const 12)

theorem tendsto_lower : Tendsto lower atTop (𝓝 eulerMascheroniConstant) := by
  unfold lower
  have hscale : Tendsto Real.invSucc atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_upper.sub ((hscale.pow 4).div_const 120)

theorem first_lt (n : ℕ) : first n < eulerMascheroniConstant :=
  (strictMono_first (Nat.lt_succ_self n)).trans_le
    (strictMono_first.monotone.ge_of_tendsto tendsto_first _)

theorem bounds (n : ℕ) : eulerMascheroniConstant ∈ Ioo (lower n) (upper n) :=
  ⟨(strictMono_lower (Nat.lt_succ_self n)).trans_le
      (strictMono_lower.monotone.ge_of_tendsto tendsto_lower _),
    lt_of_le_of_lt (strictAnti_upper.antitone.le_of_tendsto tendsto_upper _)
      (strictAnti_upper (Nat.lt_succ_self n))⟩

/-- The first three corrections expressed at the supplied harmonic index. -/
theorem bounds_harmonic {n : ℕ} (hn : 0 < n) :
    let c := (harmonic n : ℝ) - log n - 1 / (2 * (n : ℝ))
    let b := c + 1 / (12 * (n : ℝ) ^ 2)
    c < eulerMascheroniConstant ∧ eulerMascheroniConstant ∈ Ioo (b - 1 / (120 * (n : ℝ) ^ 4)) b := by
  obtain _ | n := n
  · contradiction
  have h := And.intro (first_lt n) (bounds n)
  simp only [lower, upper, first, Real.invSucc, eulerMascheroniSeq] at h
  simp only [harmonic_succ]
  push_cast
  rw [show ((harmonic n : ℝ) + ((n : ℝ) + 1)⁻¹) - log ((n : ℝ) + 1) - 1 / (2 * (n + 1)) =
      (harmonic n : ℝ) - log (n + 1) + 1 / (n + 1) / 2 by field_simp; ring]
  simpa only [div_pow, one_pow, div_div, mul_comm ((_ + 1 : ℝ) ^ _)] using h

end EulerMaclaurin

open EulerMaclaurin

theorem eulerMascheroniSeq_diff_lb {n m : ℕ} (h : n ≤ m) :
    (1 : ℝ) / (2 * (n + 1)) - 1 / (2 * (m + 1)) ≤
      eulerMascheroniSeq m - eulerMascheroniSeq n := by
  have h' := strictMono_first.monotone h
  unfold first Real.invSucc at h'
  simp only [div_div, mul_comm (_ + 1 : ℝ) 2] at h'
  linarith

theorem eulerMascheroniSeq_step_lb (n : ℕ) :
    1 / (2 * ((n : ℝ) + 1) * (n + 2)) ≤
      eulerMascheroniSeq (n + 1) - eulerMascheroniSeq n := by
  refine le_trans (le_of_eq ?_) (eulerMascheroniSeq_diff_lb (Nat.le_succ n))
  push_cast
  field_simp
  ring

theorem eulerMascheroniConstant_mem_Icc :
    eulerMascheroniConstant ∈ Icc 0.577215 0.577216 := by
  have h := bounds 15
  norm_num [lower, upper, first, Real.invSucc, eulerMascheroniSeq] at h
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h
  constructor <;> linarith [h.1, h.2, log_two_gt_d9, log_two_lt_d9]

end Real
