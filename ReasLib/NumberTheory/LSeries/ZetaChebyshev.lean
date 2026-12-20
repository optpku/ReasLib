/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.MellinTransform.Tail
import ReasLib.Analysis.Meromorphic.LogDeriv
import ReasLib.NumberTheory.LSeries.ZetaLogDirichletSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# The Chebyshev error and zero-free half-planes

The Mellin integral of `ψ(x) - x` gives the logarithmic derivative of
`(s-1) ζ(s)` up to an affine normalization. A bound by `x^q` continues
this derivative to `re s > q` and excludes every zero there.
-/

open Filter Asymptotics Complex MeasureTheory Set
open scoped ArithmeticFunction Chebyshev Topology

namespace Chebyshev

theorem locallyIntegrable_psi_ofReal : LocallyIntegrable (fun x ↦ (ψ x : ℂ)) :=
  (psi_mono.locallyIntegrable (μ := volume)).mono
    psi_mono.measurable.complex_ofReal.aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (norm_real _).le)

theorem psi_ofReal_isBigO : (fun x ↦ (ψ x : ℂ)) =O[atTop] fun x : ℝ ↦ x ^ (1 : ℝ) := by
  refine IsBigO.of_bound (Real.log 4 + 4) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Real.rpow_one, norm_real, Real.norm_of_nonneg (psi_nonneg x), Real.norm_of_nonneg hx]
  exact psi_le_const_mul_self hx

/-- Mellin representation of the logarithmic derivative by partial sums
of the von Mangoldt function. -/
theorem mul_mellinTail_psi {s : ℂ} (hs : 1 < s.re) :
    s * mellinTail 1 (fun x ↦ (ψ x : ℂ)) s = -logDeriv riemannZeta s := by
  have e (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc, Nat.succ_le_iff]
  have hsum (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, Λ k = ψ n := by
    rw [e, psi, Nat.floor_natCast]
  have hb : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n ↦ ?_)
    rw [hsum, Real.rpow_one, Real.norm_of_nonneg (psi_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact psi_le_const_mul_self (Nat.cast_nonneg n)
  have h := LSeries_eq_mul_integral_of_nonneg _ zero_le_one hs hb
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, neg_div] at h
  simpa only [mellinTail, psi, e, ofReal_sum, neg_add', logDeriv_apply] using h.symm

end Chebyshev

namespace riemannZeta

/-- The main term `x` is removed at the same time as the pole of zeta. -/
theorem logDeriv_regularized_eq_mellinTail {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta₁ s = -1 - s * mellinTail 1 (fun x ↦ (ψ x : ℂ) - x) s := by
  have hs₁ : s ≠ 1 := fun h ↦ by simp [h] at hs
  have h₁ : (-s).re < -1 := by simpa using hs
  have h₂ : (∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s)) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt h₁ zero_lt_one, ofReal_one, Complex.one_cpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq, one_div]
  have he : mellinTail 1 (fun x ↦ (ψ x : ℂ) - x) s =
      mellinTail 1 (fun x ↦ (ψ x : ℂ)) s - (s - 1)⁻¹ := by
    rw [mellinTail, mellinTail, ← h₂, ← integral_sub
      (mellinTail.integrableOn zero_lt_one Chebyshev.locallyIntegrable_psi_ofReal
        Chebyshev.psi_ofReal_isBigO hs)
      (integrableOn_Ioi_cpow_of_lt h₁ zero_lt_one)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx₀ : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hx).ne'
    dsimp only
    rw [sub_mul, cpow_sub _ _ hx₀, cpow_one, mul_div_cancel₀ _ hx₀]
  rw [he, mul_sub, Chebyshev.mul_mellinTail_psi hs, logDeriv_eq_regularized_sub hs₁
    (riemannZeta_ne_zero_of_one_lt_re hs)]
  have hn := sub_ne_zero.mpr hs₁
  field_simp
  ring

/-- A pointwise power bound for the summatory error excludes every zero
in the corresponding open half-plane. No critical-line theorem is used. -/
theorem ne_zero_of_psi_sub_id_isBigO {q : ℝ}
    (h : (ψ - id) =O[atTop] fun x : ℝ ↦ x ^ q) {s : ℂ} (hs : q < s.re) :
    riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h₁ | h₁
  · exact riemannZeta_ne_zero_of_one_le_re h₁
  let E (x : ℝ) := (ψ x : ℂ) - x
  have hl : LocallyIntegrable E :=
    Chebyshev.locallyIntegrable_psi_ofReal.sub continuous_ofReal.locallyIntegrable
  have he : E =O[atTop] fun x ↦ x ^ q := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp h
    refine IsBigO.of_bound C ?_
    filter_upwards [hC] with x hx
    simpa only [E, ← ofReal_sub, norm_real, Pi.sub_apply, id_eq] using hx
  let U := {z : ℂ | q < z.re}
  let g := fun z : ℂ ↦ -1 - z * mellinTail 1 E z
  have hg : AnalyticOnNhd ℂ g U := fun z hz ↦
    analyticAt_const.sub (analyticAt_id.mul (mellinTail.analyticOnNhd zero_lt_one hl he z hz))
  have ha : (2 : ℂ) ∈ U := by change q < (2 : ℂ).re; rw [re_ofNat]; linarith
  have hn : riemannZeta₁ 2 ≠ 0 := mt riemannZeta₁_eq_zero_iff.mp
    (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have heq : logDeriv riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [continuous_re.continuousAt.eventually
      (Ioi_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with z hz
    exact logDeriv_regularized_eq_mellinTail hz
  have hr : AnalyticOnNhd ℂ riemannZeta₁ U :=
    fun z _ ↦ differentiable_riemannZeta₁.analyticAt z
  exact mt riemannZeta₁_eq_zero_iff.mpr
    (hr.ne_zero_of_logDeriv_eq hg (isOpen_lt continuous_const continuous_re)
      (convex_halfSpace_re_gt q).isPreconnected ha hn heq hs)

end riemannZeta
