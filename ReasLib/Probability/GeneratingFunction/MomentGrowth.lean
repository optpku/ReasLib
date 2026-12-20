/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.GeneratingFunction.Analytic
public import ReasLib.Probability.Moments.Determinacy

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Moment growth and determinacy of laws on the natural numbers

The limsup of the `n`-th roots of the `n`-th moments of a law on the
natural numbers bounds the growth of the coefficients of its probability
generating function. The series is summable at complex arguments with
modulus strictly below the reciprocal of that limsup. When the limsup is
less than one, the generating function is determined by its derivatives
at one under the same growth condition. The law, viewed on the reals,
is determined by its moments.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-- The singleton mass at `n + 1`, weighted by `(n + 1) ^ (n + 1)`, is
bounded by the `(n + 1)`st moment term of the law. -/
private lemma natPmfMassMulIndexPow_leMomentTerm (p : PMF ℕ) (n : ℕ) :
    p (n + 1) * ((n + 1 : ℝ≥0∞) ^ (n + 1)) ≤
      ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure := by
  have hmono :
      ∫⁻ k, ({n + 1} : Set ℕ).indicator (fun k ↦ (k : ℝ≥0∞) ^ (n + 1)) k ∂p.toMeasure ≤
        ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure := by
    exact
      (MeasureTheory.lintegral_indicator_le
        (fun k : ℕ ↦ (k : ℝ≥0∞) ^ (n + 1)) ({n + 1} : Set ℕ)).trans
        (MeasureTheory.setLIntegral_le_lintegral _ _)
  -- Proof comment: restrict the moment integral to the singleton `{n + 1}` and evaluate that
  -- restricted integral as a constant times the singleton mass.
  calc
    p (n + 1) * ((n + 1 : ℝ≥0∞) ^ (n + 1))
        = p.toMeasure {n + 1} * ((n + 1 : ℝ≥0∞) ^ (n + 1)) := by
            rw [PMF.toMeasure_apply_singleton p (n + 1) (measurableSet_singleton _)]
    _ = ∫⁻ k, ({n + 1} : Set ℕ).indicator (fun k ↦ (k : ℝ≥0∞) ^ (n + 1)) k ∂p.toMeasure := by
          rw [MeasureTheory.lintegral_indicator (measurableSet_singleton _)]
          simp [mul_comm]
    _ ≤ ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure := hmono

/-- The strict ENNReal root bound makes the `(n + 1)`st moment term
finite and bounds its real value by `A ^ (n + 1)`. -/
private lemma natPmfMomentTerm_toReal_le_pow_of_root_lt
    (p : PMF ℕ) {A : ℝ} (hA : 0 ≤ A) {n : ℕ}
    (hn :
      (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))) <
        ENNReal.ofReal A) :
    (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure).toReal ≤ A ^ (n + 1) := by
  let momentTerm : ℝ≥0∞ := ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure
  have hMoment_lt :
      momentTerm < ENNReal.ofReal (A ^ (n + 1)) := by
    -- Proof comment: raise the root bound back to the power `n + 1` to recover a direct moment
    -- bound in `ℝ≥0∞`.
    have hn' :
        momentTerm ^ ((((n + 1 : ℕ) : ℝ))⁻¹) < ENNReal.ofReal A := by
      simpa [momentTerm, one_div] using hn
    have hpow :
        momentTerm < (ENNReal.ofReal A) ^ (((n + 1 : ℕ) : ℝ)) := by
      exact
        (ENNReal.rpow_inv_lt_iff (by positivity : 0 < (((n + 1 : ℕ) : ℝ)))).1 hn'
    have hpow' : momentTerm < ENNReal.ofReal (A ^ (((n + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hA (by positivity)]
      exact hpow
    exact hpow'.trans_eq (congrArg ENNReal.ofReal (Real.rpow_natCast A (n + 1)))
  have hMoment_ne_top : momentTerm ≠ ∞ := (lt_of_lt_of_le hMoment_lt le_top).ne
  -- Proof comment: once the moment term is finite, `ENNReal.toReal` transports the bound to an
  -- ordinary real inequality.
  exact
    (ENNReal.toReal_le_toReal hMoment_ne_top ENNReal.ofReal_ne_top).2 hMoment_lt.le |>.trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hA _))

/-- Once the `(n + 1)`st moment term is finite, the singleton mass at
`n + 1` is bounded by that moment term after applying `ENNReal.toReal`. -/
private lemma natPmfCoeff_toReal_le_momentTermToReal
    (p : PMF ℕ) {n : ℕ}
    (hMoment_ne_top :
      (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ≠ ∞) :
    (p (n + 1)).toReal ≤
      (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure).toReal := by
  have hpow_one : (1 : ℝ≥0∞) ≤ ((n + 1 : ℝ≥0∞) ^ (n + 1)) := by
    have hbase : (1 : ℝ≥0∞) ≤ (n + 1 : ℝ≥0∞) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    exact one_le_pow₀ hbase
  have hcoeff_le :
      p (n + 1) ≤ ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure := by
    calc
      p (n + 1) = p (n + 1) * 1 := by simp
      _ ≤ p (n + 1) * ((n + 1 : ℝ≥0∞) ^ (n + 1)) := by gcongr
      _ ≤ ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure :=
        natPmfMassMulIndexPow_leMomentTerm p n
  -- Proof comment: the point mass is finite automatically for a PMF, and the hypothesis gives the
  -- required finiteness of the moment term on the right.
  exact
    (ENNReal.toReal_le_toReal (p.apply_ne_top (n + 1)) hMoment_ne_top).2 hcoeff_le

/-- A strict upper bound on the `(n + 1)`st moment root yields a
direct geometric bound on the `(n + 1)`st pgf coefficient. -/
private lemma natPmfCoeffNorm_le_of_momentRoot_lt
    (p : PMF ℕ) {z : ℂ} {A : ℝ} (hA : 0 ≤ A) {n : ℕ}
    (hn :
      (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))) <
        ENNReal.ofReal A) :
    ‖(p (n + 1)).toReal * z ^ (n + 1)‖ ≤ (A * ‖z‖) ^ (n + 1) := by
  let momentTerm : ℝ≥0∞ := ∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure
  have hMoment_lt :
      momentTerm < ENNReal.ofReal (A ^ (n + 1)) := by
    -- Proof comment: the root hypothesis already gives the strict finite bound on the underlying
    -- moment term.
    have hn' :
        momentTerm ^ ((((n + 1 : ℕ) : ℝ))⁻¹) < ENNReal.ofReal A := by
      simpa [momentTerm, one_div] using hn
    have hpow :
        momentTerm < (ENNReal.ofReal A) ^ (((n + 1 : ℕ) : ℝ)) := by
      exact
        (ENNReal.rpow_inv_lt_iff (by positivity : 0 < (((n + 1 : ℕ) : ℝ)))).1 hn'
    have hpow' : momentTerm < ENNReal.ofReal (A ^ (((n + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg hA (by positivity)]
      exact hpow
    exact hpow'.trans_eq (congrArg ENNReal.ofReal (Real.rpow_natCast A (n + 1)))
  have hMoment_ne_top : momentTerm ≠ ∞ := (lt_of_lt_of_le hMoment_lt le_top).ne
  have hMoment_real :
      momentTerm.toReal ≤ A ^ (n + 1) :=
    natPmfMomentTerm_toReal_le_pow_of_root_lt p hA (n := n) hn
  have hCoeff_real :
      (p (n + 1)).toReal ≤ momentTerm.toReal :=
    natPmfCoeff_toReal_le_momentTermToReal p (n := n) hMoment_ne_top
  -- Proof comment: after rewriting the complex norm as a real product, the bound is just two
  -- monotone multiplications followed by `mul_pow`.
  calc
    ‖(p (n + 1)).toReal * z ^ (n + 1)‖
        = (p (n + 1)).toReal * ‖z‖ ^ (n + 1) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
              norm_pow]
    _ ≤ momentTerm.toReal * ‖z‖ ^ (n + 1) := by
          exact mul_le_mul_of_nonneg_right hCoeff_real (pow_nonneg (norm_nonneg z) _)
    _ ≤ A ^ (n + 1) * ‖z‖ ^ (n + 1) := by
          exact mul_le_mul_of_nonneg_right hMoment_real (pow_nonneg (norm_nonneg z) _)
    _ = (A * ‖z‖) ^ (n + 1) := by rw [mul_pow]

/-- Inside the reciprocal-radius disk, the shifted pgf coefficients are
eventually bounded by a geometric sequence. -/
private lemma natPmfEventuallyLeGeom_of_norm_lt_invLimsupMomentRoot
    (p : PMF ℕ) {z : ℂ}
    (hz :
      ENNReal.ofReal ‖z‖ <
        (limsup
            (fun n : ℕ ↦
              (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
            atTop)⁻¹)
    (hz0 : z ≠ 0) :
    ∃ A : ℝ, 0 ≤ A ∧ A * ‖z‖ < 1 ∧
      ∀ᶠ n in atTop, ‖(p (n + 1)).toReal * z ^ (n + 1)‖ ≤ (A * ‖z‖) ^ (n + 1) := by
  let momentRoot : ℕ → ℝ≥0∞ :=
    fun n : ℕ ↦ (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ)))
  let β : ℝ≥0∞ := limsup momentRoot atTop
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hβ_lt_invNorm : β < ENNReal.ofReal (‖z‖⁻¹) := by
    -- Proof comment: rewrite the reciprocal-radius hypothesis once so that `exists_between`
    -- can choose a real radius majorant `A`.
    have hβ_lt_inv : β < (ENNReal.ofReal ‖z‖)⁻¹ := by
      simpa [β, momentRoot] using (ENNReal.lt_inv_iff_lt_inv).1 hz
    simpa [ENNReal.ofReal_inv_of_pos hnorm_pos] using hβ_lt_inv
  rcases ENNReal.lt_iff_exists_real_btwn.1 hβ_lt_invNorm with ⟨A, hA_nonneg, hβA, hA_lt⟩
  have hA_lt_invNorm_real : A < ‖z‖⁻¹ := by
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hnorm_pos)).1 hA_lt
  have hAz_lt_one : A * ‖z‖ < 1 := by
    have hmul : A * ‖z‖ < ‖z‖⁻¹ * ‖z‖ := by
      exact mul_lt_mul_of_pos_right hA_lt_invNorm_real hnorm_pos
    simpa [hnorm_pos.ne', mul_comm, mul_left_comm, mul_assoc] using hmul
  have htailRoot : ∀ᶠ n in atTop, momentRoot n < ENNReal.ofReal A := by
    exact eventually_lt_of_limsup_lt (by simpa [β] using hβA)
  refine ⟨A, hA_nonneg, hAz_lt_one, ?_⟩
  filter_upwards [htailRoot] with n hn
  -- Proof comment: the rebuilt coefficient lemma consumes the eventual root bound without any
  -- further ENNReal normalization in the main theorem.
  simpa [momentRoot] using natPmfCoeffNorm_le_of_momentRoot_lt p (z := z) hA_nonneg (n := n) hn

/-- For an `ℕ`-valued law, the pgf power series converges at every
complex point `z` with `|z|` strictly smaller than the reciprocal of the limsup of the extended
moment roots. -/
theorem PGF.summable_of_norm_lt_inv_moment_root_limsup (p : PMF ℕ) {z : ℂ}
    (hz :
      ENNReal.ofReal ‖z‖ <
        (limsup
            (fun n : ℕ ↦
              (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
            atTop)⁻¹) :
    Summable (fun n : ℕ ↦ (p n).toReal * z ^ n) := by
  by_cases hz0 : z = 0
  · subst hz0
    have htail :
        Summable (fun n : ℕ ↦ (p (n + 1)).toReal * (0 : ℂ) ^ (n + 1)) := by
      simp
    -- Proof comment: after the first term, the pgf series at `z = 0` is identically zero.
    simpa using
      (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ (p n).toReal * (0 : ℂ) ^ n) 1).1 htail
  rcases natPmfEventuallyLeGeom_of_norm_lt_invLimsupMomentRoot p hz hz0 with
    ⟨A, hA_nonneg, hAz_lt_one, htailBound⟩
  have hGeom :
      Summable (fun n : ℕ ↦ (A * ‖z‖) ^ (n + 1)) := by
    -- Proof comment: the comparison sequence is just the geometric series with ratio `A * ‖z‖`,
    -- shifted by one index.
    exact
      (_root_.summable_nat_add_iff 1).2
        (summable_geometric_of_lt_one (mul_nonneg hA_nonneg (norm_nonneg z)) hAz_lt_one)
  have hTailSummable :
      Summable (fun n : ℕ ↦ (p (n + 1)).toReal * z ^ (n + 1)) := by
    -- Proof comment: compare the shifted tail termwise against the geometric majorant produced by
    -- the limsup hypothesis.
    exact Summable.of_norm_bounded_eventually_nat hGeom htailBound
  -- Proof comment: summability of the shifted tail is equivalent to summability of the whole pgf
  -- series.
  simpa using
    (_root_.summable_nat_add_iff (f := fun n : ℕ ↦ (p n).toReal * z ^ n) 1).1 hTailSummable

/-- If two `ℕ`-valued laws have root-limsup
strictly smaller than `1` and the same derivatives of their pgfs at `1`, then their pgfs agree. -/
theorem PGF.real_eq_of_iteratedDeriv_eq_of_moment_root_limsup_lt_one
    {p q : PMF ℕ}
    (hpβ :
      limsup
          (fun n : ℕ ↦
            (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
          atTop < 1)
    (hqβ :
      limsup
          (fun n : ℕ ↦
            (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂q.toMeasure) ^ (1 / ((n + 1 : ℝ))))
          atTop < 1)
    (h_deriv :
      ∀ n : ℕ,
        iteratedDeriv n (probabilityGeneratingFunctionReal p) 1 =
          iteratedDeriv n (probabilityGeneratingFunctionReal q) 1) :
    probabilityGeneratingFunctionReal p = probabilityGeneratingFunctionReal q := by
  let βp : ℝ≥0∞ :=
    limsup
      (fun n : ℕ ↦
        (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
      atTop
  let βq : ℝ≥0∞ :=
    limsup
      (fun n : ℕ ↦
        (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂q.toMeasure) ^ (1 / ((n + 1 : ℝ))))
      atTop
  have hpInv : (1 : ℝ≥0∞) < βp⁻¹ := by
    -- Proof comment: `βp < 1` means the reciprocal radius for `p` is strictly larger than `1`.
    simpa [βp] using (ENNReal.one_lt_inv.2 hpβ)
  have hqInv : (1 : ℝ≥0∞) < βq⁻¹ := by
    -- Proof comment: the same reciprocal-radius statement holds for `q`.
    simpa [βq] using (ENNReal.one_lt_inv.2 hqβ)
  rcases ENNReal.lt_iff_exists_real_btwn.1 (lt_min hpInv hqInv) with
    ⟨r, hr_nonneg, hOne, hrq⟩
  have hr : 1 < r := by
    simpa using hOne
  have hpRadius : ENNReal.ofReal r < βp⁻¹ := lt_of_lt_of_le hrq (min_le_left _ _)
  have hqRadius : ENNReal.ofReal r < βq⁻¹ := lt_of_lt_of_le hrq (min_le_right _ _)
  have hpSummableComplex :
      Summable (fun n : ℕ ↦ (p n).toReal * (r : ℂ) ^ n) := by
    -- Proof comment: The full reciprocal disk gives convergence at every complex point inside the reciprocal
    -- limsup radius; here we choose the common real point `r > 1`.
    refine PGF.summable_of_norm_lt_inv_moment_root_limsup (p := p) (z := (r : ℂ)) ?_
    simpa [βp, Complex.norm_real, abs_of_nonneg hr_nonneg] using hpRadius
  have hqSummableComplex :
      Summable (fun n : ℕ ↦ (q n).toReal * (r : ℂ) ^ n) := by
    -- Proof comment: apply the same radius argument to `q`.
    refine PGF.summable_of_norm_lt_inv_moment_root_limsup (p := q) (z := (r : ℂ)) ?_
    simpa [βq, Complex.norm_real, abs_of_nonneg hr_nonneg] using hqRadius
  have hpSummable :
      Summable (fun n : ℕ ↦ (p n).toReal * r ^ n) := by
    -- Proof comment: the complex summability statement is really the real pgf series viewed
    -- through `Complex.ofReal`.
    rw [← Complex.summable_ofReal]
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hpSummableComplex
  have hqSummable :
      Summable (fun n : ℕ ↦ (q n).toReal * r ^ n) := by
    -- Proof comment: use the same real-to-complex bridge for `q`.
    rw [← Complex.summable_ofReal]
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hqSummableComplex
  exact probabilityGeneratingFunctionReal_eq_of_iteratedDeriv_eq_of_summable
    hr hpSummable hqSummable h_deriv

/-- A summable pgf series at a real point `r > 1` gives an integrable
exponential moment for the embedded `ℕ`-valued law. -/
private theorem natPmfIntegrableExpAbs_of_pgfSeriesSummable
    (p : PMF ℕ) {r : ℝ} (hr : 1 < r)
    (hs :
      Summable (fun n : ℕ ↦ (p n).toReal * r ^ n)) :
    Integrable (fun k : ℕ ↦ Real.exp (Real.log r * |(k : ℝ)|)) p.toMeasure := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hweight :
      ∀ k : ℕ, Real.exp (Real.log r * |(k : ℝ)|) = r ^ k := by
    intro k
    -- Proof comment: on `ℕ`, `|k| = k`, so the exponential weight is exactly the geometric term.
    rw [abs_of_nonneg (Nat.cast_nonneg k), mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
  have hsumDirac :
      Summable
        (fun k : ℕ ↦
          (p k).toReal * ‖Real.exp (Real.log r * |(k : ℝ)|)‖) := by
    -- Proof comment: after normalizing the exponential weight, the summable norm series is
    -- literally the assumed pgf series.
    have hseries :
        (fun k : ℕ ↦ (p k).toReal * ‖Real.exp (Real.log r * |(k : ℝ)|)‖) =
          fun k : ℕ ↦ (p k).toReal * r ^ k := by
      funext k
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), hweight]
    rw [hseries]
    exact hs
  have hsumMeasure :
      Integrable
        (fun k : ℕ ↦ Real.exp (Real.log r * |(k : ℝ)|))
        (Measure.sum fun k : ℕ ↦ p k • Measure.dirac k) := by
    -- Proof comment: on the discrete sum-of-diracs measure, integrability is equivalent to the
    -- summability of the singleton-weighted norms.
    rw [MeasureTheory.integrable_sum_dirac_iff
      (x := fun k : ℕ ↦ k)
      (c := fun k : ℕ ↦ p k)
      (f := fun k : ℕ ↦ Real.exp (Real.log r * |(k : ℝ)|))
      (fun k ↦ p.apply_ne_top k)]
    simpa using hsumDirac
  have hsum :
      (Measure.sum fun k : ℕ ↦ p k • Measure.dirac k) = p.toMeasure := by
    simpa [PMF.toMeasure_apply_singleton, measurableSet_singleton] using
      (Measure.sum_smul_dirac (μ := p.toMeasure))
  rwa [hsum] at hsumMeasure

/-- If an `ℕ`-valued law has root-limsup strictly
smaller than `1`, then the associated real-valued law `k ↦ k` is moment determinate. -/
theorem isMomentDeterminate_natPMF_of_moment_root_limsup_lt_one
    (p : PMF ℕ)
    (hpβ :
      limsup
          (fun n : ℕ ↦
            (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
          atTop < 1)
    :
    IsMomentDeterminate p.toMeasure (fun k : ℕ ↦ (k : ℝ)) := by
  let β : ℝ≥0∞ :=
    limsup
      (fun n : ℕ ↦
        (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
      atTop
  have hInv : (1 : ℝ≥0∞) < β⁻¹ := by
    -- Proof comment: `β < 1` says the reciprocal convergence radius is strictly larger than `1`.
    simpa [β] using (ENNReal.one_lt_inv.2 hpβ)
  rcases ENNReal.lt_iff_exists_real_btwn.1 hInv with ⟨r, hr_nonneg, hOne, hrRadius⟩
  have hr : 1 < r := by
    simpa using hOne
  have hSummableComplex :
      Summable (fun n : ℕ ↦ (p n).toReal * (r : ℂ) ^ n) := by
    -- Proof comment: The reciprocal disk supplies convergence of the pgf series at the chosen radius.
    refine PGF.summable_of_norm_lt_inv_moment_root_limsup (p := p) (z := (r : ℂ)) ?_
    simpa [β, Complex.norm_real, abs_of_nonneg hr_nonneg] using hrRadius
  have hSummable :
      Summable (fun n : ℕ ↦ (p n).toReal * r ^ n) := by
    -- Proof comment: convert the complex convergence statement back to the real pgf series.
    rw [← Complex.summable_ofReal]
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using hSummableComplex
  have hExp :
      Integrable (fun k : ℕ ↦ Real.exp (Real.log r * |(k : ℝ)|)) p.toMeasure :=
    natPmfIntegrableExpAbs_of_pgfSeriesSummable p hr hSummable
  -- Proof comment: Apply the method of moments to the real-valued embedding `ℕ → ℝ`.
  exact
    (method_of_moments_of_integrable_exp_abs_map
      (P := p.toMeasure) (X := fun k : ℕ ↦ (k : ℝ))
      MeasurableEmbedding.natCast.measurable (Real.log_pos hr) hExp).2

/-- If the extended moment-root limsup of `p` is strictly below one, then a PMF `q` with
finite absolute moments of every order and the same raw moments equals `p`. -/
theorem natPMF_eq_of_moments_of_moment_root_limsup_lt_one
    {p q : PMF ℕ}
    (hpβ :
      limsup
          (fun n : ℕ ↦
            (∫⁻ k, (k : ℝ≥0∞) ^ (n + 1) ∂p.toMeasure) ^ (1 / ((n + 1 : ℝ))))
          atTop < 1)
    (hq_moments : ∀ n : ℕ, Integrable (fun k : ℕ ↦ |(k : ℝ)| ^ n) q.toMeasure)
    (h_mom :
      ∀ n : ℕ,
        moment (fun k : ℕ ↦ (k : ℝ)) n p.toMeasure =
          moment (fun k : ℕ ↦ (k : ℝ)) n q.toMeasure) :
    p = q := by
  let h_det : IsMomentDeterminate p.toMeasure (fun k : ℕ ↦ (k : ℝ)) :=
    isMomentDeterminate_natPMF_of_moment_root_limsup_lt_one p hpβ
  let h_nat_embedding : MeasurableEmbedding (fun k : ℕ ↦ (k : ℝ)) :=
    MeasurableEmbedding.natCast
  have hmap :
      p.toMeasure.map (fun k : ℕ ↦ (k : ℝ)) =
        q.toMeasure.map (fun k : ℕ ↦ (k : ℝ)) :=
    h_det.map_eq q.toMeasure (fun k : ℕ ↦ (k : ℝ)) h_nat_embedding.measurable hq_moments h_mom
  exact PMF.toMeasure_injective <| h_nat_embedding.map_injective hmap

end ProbabilityTheory
