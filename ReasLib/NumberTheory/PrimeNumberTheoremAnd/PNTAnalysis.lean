/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.PrimeAsymptotics
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.MellinContourBounds

/-!
# From a zero-free region to the prime number theorem

Let the width be `A / (log T)^n`. We balance the three errors by taking
`u = (2 A log X)^(1/(1+n))`, `T = exp u` and `ε = exp (-u/2)`. This gives
`1/(ε T) = ε` and `X^(1 - A/(log T)^n) = X ε` exactly. The case `n = 0`
then gives a power saving with exponent equal to the strip width.
-/

open Filter Asymptotics Real Set
open scoped Chebyshev Topology

namespace riemannZeta.LogDerivRegion

variable {A n m : ℝ} (h : LogDerivRegion A n m)

include h

/-- At the balanced height the three leading error scales coincide. -/
private theorem balance {X : ℝ} (hX : 3 < X) :
    let r := 1 / (1 + n)
    let u := (2 * A) ^ r * log X ^ r
    let ε := exp (-u / 2)
    exp u ≤ X ∧ ε ^ 2 * exp u = 1 ∧ X ^ (1 - A / log (exp u) ^ n) = X * ε := by
  intro r u ε
  have hA := h.width.1
  have hn := h.nonneg
  have hX₀ : 0 < X := by linarith
  have hl := Real.one_lt_log_of_three_le hX.le
  have hl₀ := zero_lt_one.trans hl
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by linarith : 0 < 1 + n)).mpr (by linarith)
  have hu : 0 < u := by unfold u; positivity
  have hpow : u ^ n * u = 2 * A * log X := by
    rw [← Real.rpow_add_one hu.ne', add_comm n 1]
    unfold u r
    rw [← Real.mul_rpow (by positivity) hl₀.le, one_div,
      Real.rpow_inv_rpow (by positivity) (by positivity)]
  refine ⟨(Real.le_log_iff_exp_le hX₀).mp ?_, ?_, ?_⟩
  · calc
      (2 * A) ^ r * log X ^ r ≤ (1 : ℝ) ^ r * log X ^ (1 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow (by positivity) (by linarith [h.width.2]) hr.le)
          (Real.rpow_le_rpow_of_exponent_le hl.le hr₁) (by positivity) (by positivity)
      _ = log X := by simp
  · unfold ε
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -u / 2 + -u / 2 + u = 0 by ring, Real.exp_zero]
  · rw [Real.log_exp, Real.rpow_def_of_pos hX₀]
    have he : log X * (1 - A / u ^ n) = log X + -u / 2 := by
      have hne : 0 < u ^ n := by positivity
      field_simp
      linarith
    rw [he, Real.exp_add, Real.exp_log hX₀]

/-- Explicit rate with the logarithmic loss retained. -/
@[blueprint "GenStrengthPNT"
  (title := "Prime number theorem from a zero-free strip")
  (statement := /-- For width $A/(\log T)^n$ and logarithmic derivative
    $O((\log T)^m)$, put $r=1/(1+n)$ and $d=(2A)^r/2$. Then
    $\psi(x)-x=O(x e^{-d(\log x)^r} (\log x)^{m+1})$. -/)
  (proof := /-- Use the single rectangular shift, with $T=\exp((2A\log x)^r)$
    and smoothing width $T^{-1/2}$. -/)]
theorem psi_sub_id_isBigO :
    (ψ - id) =O[atTop] fun X : ℝ ↦
      X * exp (-((2 * A) ^ (1 / (1 + n)) / 2) * log X ^ (1 / (1 + n))) *
        log X ^ (m + 1) := by
  obtain ⟨C, _, ε₀, hε₀, hb⟩ := h.exists_psi_bound
  let r := 1 / (1 + n)
  let u (X : ℝ) := (2 * A) ^ r * log X ^ r
  have hn := h.nonneg
  have hA := h.width.1
  have hr : 0 < r := by unfold r; positivity
  have hu : Tendsto u atTop atTop :=
    ((tendsto_rpow_atTop hr).comp Real.tendsto_log_atTop).const_mul_atTop (by positivity)
  have he : Tendsto (fun X ↦ exp (-(u X) / 2)) atTop (𝓝 0) := by
    simp_rw [neg_div, Real.exp_neg]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (hu.atTop_div_const (by norm_num)))
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop 3, he.eventually_lt_const hε₀,
    (Real.tendsto_exp_atTop.comp hu).eventually_ge_atTop 3] with X hX hε hT
  obtain ⟨ht, h₁, h₂⟩ := h.balance hX
  have hbound := hb hX ⟨Real.exp_pos _, hε⟩ ⟨hT, ht⟩ h₁ h₂.le
  have hx : 0 < X := by linarith
  have hl := Real.log_pos (show 1 < X by linarith)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ X * exp _ * log X ^ (m + 1)), ← mul_assoc,
    show -((2 * A) ^ (1 / (1 + n)) / 2) * log X ^ (1 / (1 + n)) = -(u X) / 2 by
      unfold u r; ring]
  exact hbound

/-- Every smaller exponential constant removes the logarithmic loss. -/
theorem psi_sub_id_isLittleO {c : ℝ} (hc : c < (2 * A) ^ (1 / (1 + n)) / 2) :
    (ψ - id) =o[atTop] fun X : ℝ ↦ X * exp (-c * log X ^ (1 / (1 + n))) := by
  have hn := h.nonneg
  exact h.psi_sub_id_isBigO.trans_isLittleO
    (Real.isLittleO_mul_exp_log_rpow_of_lt id (m + 1) hc (by positivity))

end riemannZeta.LogDerivRegion
