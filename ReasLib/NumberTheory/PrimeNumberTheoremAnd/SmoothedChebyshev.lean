/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Integration reference: https://github.com/math-inc/strongpnt
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Topology.Algebra.InfiniteSum.Cutoff
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.MellinCalculus
import ReasLib.NumberTheory.LSeries.MellinInversion
import ReasLib.Analysis.Complex.RectangularContour.Basic
import ReasLib.Analysis.Complex.VerticalIntegral
import ReasLib.Analysis.Meromorphic.Conjugation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Algebra.Group.Support
import ReasLib.Analysis.Calculus.SmoothCutoff
import ReasLib.NumberTheory.LSeries.LogDerivRegion
import ReasLib.NumberTheory.LSeries.ZetaLogDirichletSeries
import Mathlib.NumberTheory.Chebyshev

/-!
# Smoothed Chebyshev sums and Mellin inversion

The smoothed sum approximates Mathlib’s Chebyshev function `ψ`.
The support of the transition controls the error in terms of `ε X log X`.
-/

open scoped Chebyshev

set_option lang.lemmaCmd true
set_option maxHeartbeats 400000

open Set Function Filter Complex Real

open ArithmeticFunction (vonMangoldt)

local notation (name := mellintransform2) "𝓜" => (mellin : (ℝ → ℂ) → ℂ → ℂ)

local notation "Λ" => vonMangoldt


namespace Chebyshev

theorem psi_eq_sum_range (x : ℝ) :
    ψ x = ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n := by
  rw [psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]

end Chebyshev

attribute [blueprint "ChebyshevPsi"
  (statement := /-- The summatory von Mangoldt function is
    $\psi(x)=\sum_{n\le x}\Lambda(n)$. -/)
  (latexEnv := "definition")] Chebyshev.psi

attribute [blueprint "LogDerivativeDirichlet"
  (statement := /-- For $\Re s>1$, the absolutely convergent Dirichlet series
    $\sum_{n\ge 1}\Lambda(n)n^{-s}$ equals $-\zeta'(s)/\zeta(s)$. -/)]
  ArithmeticFunction.hasSum_vonMangoldt_div_cpow

noncomputable abbrev SmoothedChebyshevIntegrand (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ (- deriv riemannZeta s) / riemannZeta s *
    𝓜 ((Smooth1 SmoothingF ε) ·) s * (X : ℂ) ^ s

@[blueprint "SmoothedChebyshev"
  (statement := /-- Put $b=1+1/\log X$. The smoothed sum is the integral
    of $-\zeta'(s)\mathcal{M}(w_\epsilon)(s)X^s/\zeta(s)$ on $\Re s=b$,
    divided by $2\pi i$. -/)
  (latexEnv := "definition")]
noncomputable def SmoothedChebyshev (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ :=
  VerticalIntegral' (SmoothedChebyshevIntegrand SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹)

open ComplexConjugate

lemma smoothedChebyshevIntegrand_conj {SmoothingF : ℝ → ℝ} {ε X : ℝ} (Xpos : 0 < X) (s : ℂ) :
    SmoothedChebyshevIntegrand SmoothingF ε X (conj s) = conj (SmoothedChebyshevIntegrand SmoothingF ε X s) := by
  unfold SmoothedChebyshevIntegrand
  simp only [map_mul, map_div₀, map_neg]
  congr
  · exact Complex.deriv_conj_of_commute riemannZeta_conj s
  · exact riemannZeta_conj s
  · unfold mellin
    rw[← integral_conj]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x xpos
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]
    congr
    nth_rw 1 [← map_one conj]
    rw[← map_sub, Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg xpos.le]
    exact Real.pi_ne_zero.symm
  · rw[Complex.cpow_conj, Complex.conj_ofReal]
    rw[Complex.arg_ofReal_of_nonneg Xpos.le]
    exact Real.pi_ne_zero.symm

open MeasureTheory

namespace PrimeNumberTheoremAnd

/-- The data used for Mellin inversion. All the estimates below use the
same normalized kernel. One continuous derivative is sufficient. -/
structure MellinKernel where
  ν : ℝ → ℝ
  smooth : ContDiff ℝ 1 ν
  supp : support ν ⊆ Icc (1 / 2) 2
  nonneg : ∀ t > 0, 0 ≤ ν t
  mass : ∫ t in Ioi 0, ν t / t = 1

namespace MellinKernel

theorem exists_kernel : Nonempty MellinKernel := by
  obtain ⟨ν, hd, hp, hs, hm⟩ :=
    Real.exists_mellin_bump (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  exact ⟨ν, hd.of_le (by simp), hs.subset.trans Ioo_subset_Icc_self, fun t _ ↦ hp t, hm⟩

variable (k : MellinKernel)

/-- Quadratic decay gives absolute integrability on a vertical line. -/
theorem integrable_mellin {ε σ : ℝ} (hε : ε ∈ Ioo 0 1) (hσ : σ ∈ Ioc 1 2) :
    MeasureTheory.Integrable
      (fun (y : ℝ) ↦ 𝓜 (fun x ↦ (Smooth1 k.ν ε x : ℂ)) (σ + y * I)) := by
  have hσ₀ := zero_lt_one.trans hσ.1
  obtain ⟨c, _, hc⟩ := MellinOfSmooth1b k.smooth k.supp
  refine Integrable.mono' ((integrable_inv_norm_sq_vertical hσ₀.ne').const_mul (c / ε))
    (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun t ↦ ?_)
  · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    exact (Smooth1MellinDifferentiable k.smooth k.supp hε k.nonneg k.mass
      (s := σ + t * I) (by simpa using hσ₀)).continuousAt.comp (f := fun y : ℝ ↦ (σ : ℂ) + y * I) (by fun_prop)
  · simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using
      hc (σ + t * I) (by simpa using (show σ ∈ Ioc (0 : ℝ) 2 from ⟨hσ₀, hσ.2⟩)) ε hε

theorem right_edge {X : ℝ} (hX : 3 < X) :
    1 + (Real.log X)⁻¹ ∈ Ioc (1 : ℝ) 2 ∧
    X ^ (1 + (Real.log X)⁻¹) = X * Real.exp 1 := by
  have hl := Real.one_lt_log_of_three_le hX.le
  have hp := zero_lt_one.trans hl
  refine ⟨⟨lt_add_of_pos_right _ (by positivity), by linarith [inv_lt_one_of_one_lt₀ hl]⟩, ?_⟩
  have hx : 0 < X := by linarith
  rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_inv_log hx (by linarith)]

@[blueprint "SmoothedChebyshevDirichlet"
  (statement := /-- If $X>3$ and $0<\epsilon<1$, then
    $\psi_\epsilon(X)=\sum_{n\ge 1}\Lambda(n)w_\epsilon(n/X)$. -/)
  (proof := /-- Apply Mellin inversion for Dirichlet series on the line
    $b=1+1/\log X$. Quadratic decay gives vertical integrability. -/)]
theorem smoothed_eq_tsum {X ε : ℝ} (hX : 3 < X) (hε : ε ∈ Ioo 0 1) :
    SmoothedChebyshev k.ν ε X = ↑(∑' n, Λ n * Smooth1 k.ν ε (n / X)) := by
  let σ := 1 + (Real.log X)⁻¹
  have hX₀ : 0 < X := by linarith
  have hσ : σ ∈ Ioc (1 : ℝ) 2 := (right_edge hX).1
  have hi := k.integrable_mellin hε hσ
  have hf := Smooth1MellinConvergent k.smooth k.supp hε k.nonneg k.mass
    (s := (σ : ℂ)) (ofReal_re _ ▸ zero_lt_one.trans hσ.1)
  have hs := (ArithmeticFunction.LSeriesSummable_vonMangoldt
    (s := (σ : ℂ)) hσ.1).hasSum_mellin (by simp) hX₀ hf hi (fun x hx ↦
      continuous_ofReal.continuousAt.comp (Smooth1ContinuousAt k.smooth k.nonneg k.supp hε.1 hx))
  have hz (t : ℝ) := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := σ + t * I) (by simpa using hσ.1)
  rw [ofReal_tsum]
  simp_rw [ofReal_mul]
  rw [hs.tsum_eq]
  simp_rw [hz]
  unfold SmoothedChebyshev VerticalIntegral' VerticalIntegral SmoothedChebyshevIntegrand
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← div_div, div_mul_cancel₀ _ I_ne_zero]

@[blueprint "SmoothedChebyshevClose"
  (statement := /-- For $X>3$ and $0<\epsilon<1$,
    $|\psi_\epsilon(X)-\psi(X)|\le (3X\epsilon+1)2\log X$. -/)
  (proof := /-- The two cutoffs agree outside the transition interval.
    Sum the pointwise logarithmic bound over its integers. -/)]
theorem norm_smoothed_sub_psi_le {X ε : ℝ} (hX : 3 < X) (hε : ε ∈ Ioo 0 1) :
    ‖SmoothedChebyshev k.ν ε X - ψ X‖ ≤ (3 * X * ε + 1) * (2 * Real.log X) := by
  rw [k.smoothed_eq_tsum hX hε,
    Chebyshev.psi_eq_sum_range, ← ofReal_sub, norm_real]
  obtain ⟨_, _, rfl, hl⟩ := Smooth1Properties_below k.supp k.mass
  obtain ⟨_, _, rfl, hr⟩ := Smooth1Properties_above k.supp
  let a := X * (1 - ε)
  let b := X * (1 + 2 * ε)
  have hX₀ : 0 < X := by linarith
  have ha : 0 ≤ a := mul_nonneg hX₀.le (sub_nonneg.mpr hε.2.le)
  have hx : X ∈ Icc a b :=
    ⟨mul_le_of_le_one_right hX₀.le (sub_le_self _ hε.1.le),
      le_mul_of_one_le_right hX₀.le (by linarith [hε.1])⟩
  have h₂ : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have pos (n : ℕ) (hn : 0 < (n : ℝ)) : 0 < (n : ℝ) / X := div_pos hn hX₀
  have hb : b ≤ X ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [hε.2]) hX₀.le
  let w (n : ℕ) := Smooth1 k.ν ε (n / X)
  have hlo (n : ℕ) (hn : 0 < n) (h : (n : ℝ) ≤ a) : w n = 1 := by
    apply hl ε _ hε.1 (pos n (by exact_mod_cast hn))
    exact ((div_le_iff₀' hX₀).mpr h).trans
      (sub_le_sub_left (mul_le_of_le_one_left hε.1.le h₂.le) _)
  have hhi (n : ℕ) (h : b < n) : w n = 0 := by
    apply hr ε _ hε
    refine le_trans ?_ ((le_div_iff₀' hX₀).mpr h.le)
    gcongr <;> linarith [hε.1]
  have hw (n : ℕ) (hn : (n : ℝ) ∈ Ioc a b) : w n ∈ Icc 0 1 :=
    ⟨Smooth1Nonneg k.nonneg (pos n (ha.trans_lt hn.1)) hε.1,
      Smooth1LeOne k.nonneg k.mass hε.1 (pos n (ha.trans_lt hn.1))⟩
  have hΛ (n : ℕ) (hn : (n : ℝ) ∈ Ioc a b) : ‖Λ n‖ ≤ 2 * Real.log X := by
    rw [Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    simpa using Real.log_le_log (ha.trans_lt hn.1) (hn.2.trans hb)
  have h := norm_tsum_smul_sub_sum_range_le_mul (f := vonMangoldt) (w := w)
    ArithmeticFunction.map_zero ha hx hlo hhi hw
    (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))) hΛ
  rw [show b - a + 1 = 3 * X * ε + 1 by unfold b a; ring] at h
  simpa only [w, smul_eq_mul, mul_comm (Smooth1 _ _ _)] using! h

theorem mellin_one_le :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ ε ∈ Ioo 0 ε₀, ‖𝓜 ((Smooth1 k.ν ε) ·) 1 - 1‖ ≤ c * ε := by
  have := MellinOfSmooth1c k.smooth k.supp k.mass
  rw [Asymptotics.isBigO_iff'] at this
  rcases this with ⟨c, cpos, hc⟩
  unfold Filter.Eventually at hc
  rw [mem_nhdsGT_iff_exists_Ioo_subset] at hc
  rcases hc with ⟨ε₀, ε₀pos, h⟩
  refine ⟨ε₀, c, ε₀pos, cpos, fun ε hε ↦ ?_⟩
  specialize h hε
  rw [mem_ofPred_eq, id_eq, norm_of_nonneg hε.1.le] at h
  exact h

end MellinKernel
end PrimeNumberTheoremAnd
