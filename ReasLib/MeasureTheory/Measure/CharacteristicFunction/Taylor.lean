/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import ReasLib.Analysis.Complex.ExpTaylor
import ReasLib.Probability.Moments.AbsoluteMoment

/-!
# Taylor expansions of characteristic functions

A real probability measure with finite second moment has a quadratic
characteristic-function expansion at zero. The first two moments determine
the linear and quadratic coefficients, and the remainder is `o(t²)`.

For expansions about an arbitrary frequency, the module bounds the
truncation error by a factorial-scaled absolute moment. It gives convergence
of the Taylor sums when the scaled moments tend to zero or when the
corresponding exponential of the absolute value is integrable.
-/

public section

open scoped Topology

namespace MeasureTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The second-order Taylor polynomial of the characteristic function at zero has constant
coefficient one and linear and quadratic coefficients determined by the first two moments. -/
private lemma taylorWithinEval_charFun_quadratic_zero (hμ : MemLp id 2 μ) (t : ℝ) :
    taylorWithinEval (charFun μ) 2 Set.univ 0 t =
      1
        + Complex.I * (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ)
        - (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) := by
  -- Proof comment: expand mathlib's Taylor formula at `0` and collect the first three moments.
  calc
    taylorWithinEval (charFun μ) 2 Set.univ 0 t =
        ∑ k ∈ Finset.range (2 + 1), (k.factorial : ℂ)⁻¹ * (t * Complex.I) ^ k * (∫ x, x ^ k ∂μ) :=
          MeasureTheory.taylorWithinEval_charFun_zero (μ := μ) hμ t
    _ =
        1
          + Complex.I * (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ)
          - (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ) := by
          simp [Finset.sum_range_succ]
          ring_nf
          norm_num [Complex.I_sq]

/-- The factorial-scaled Taylor monomial in `h * x` splits into a coefficient in `h` and a power
of `x`. -/
private lemma oscillatory_taylor_term_eq (h x : ℝ) (k : ℕ) :
    ((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ) =
      (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) * (x : ℂ) ^ k := by
  -- Proof comment: commute the scalar factors once, then split the power across the product.
  calc
    ((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ) =
        (((h : ℂ) * (x : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ) := by
          simp [mul_assoc]
    _ = ((((Complex.I * (h : ℂ)) * (x : ℂ)) ^ k) / (k.factorial : ℂ)) := by
          congr 1
          ring
    _ = (((Complex.I * (h : ℂ)) ^ k) * (x : ℂ) ^ k) / (k.factorial : ℂ) := by
          rw [mul_pow]
    _ = (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) * (x : ℂ) ^ k := by
          field_simp

/-- For a probability measure with a finite second moment, the difference between the
characteristic function and its quadratic moment polynomial, divided by the square of the
argument, tends to zero at zero. -/
private lemma tendsto_charFun_quadratic_remainder_div_sq (hμ : MemLp id 2 μ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        ((t ^ 2)⁻¹ : ℝ) •
          (charFun μ t -
            (1
              + Complex.I * (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ)
              - (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ))))
      (𝓝 0) (𝓝 0) := by
  -- Proof comment: apply Taylor's theorem in quotient form and rewrite the Taylor polynomial using
  -- the explicit second-order moment formula already established above.
  have hTaylor :
      Filter.Tendsto
        (fun t : ℝ ↦
          ((t ^ 2)⁻¹ : ℝ) •
            (charFun μ t - taylorWithinEval (charFun μ) 2 Set.univ 0 t))
        (𝓝 0) (𝓝 0) := by
    simpa only [nhdsWithin_univ, sub_zero] using
      (taylor_tendsto (f := charFun μ) (x₀ := 0) (n := 2) (s := Set.univ)
        convex_univ (Set.mem_univ 0) (MeasureTheory.contDiff_charFun (μ := μ) hμ).contDiffOn)
  refine hTaylor.congr' ?_
  filter_upwards with t
  rw [taylorWithinEval_charFun_quadratic_zero (μ := μ) hμ t]

/-- For nonzero real `t`, multiplying the inverse-square scalar action on a complex number by
the complex square of `t` recovers that number. -/
private lemma inv_sq_smul_mul_sq {t : ℝ} (ht : t ≠ 0) (z : ℂ) :
    (((t ^ 2)⁻¹ : ℝ) • z) * (t : ℂ) ^ 2 = z := by
  -- Proof comment: rewrite the real scalar action as complex multiplication, cast the inverse
  -- square into `ℂ`, and cancel the nonzero factor `(t : ℂ)^2`.
  have htz : (t : ℂ) ≠ 0 := by
    intro hzero
    apply ht
    exact_mod_cast hzero
  have hpow : (t : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 htz
  calc
    (((t ^ 2)⁻¹ : ℝ) • z) * (t : ℂ) ^ 2 =
        ((((t ^ 2)⁻¹ : ℝ) : ℂ) * z) * (t : ℂ) ^ 2 := by
          simp
    _ = ((((t ^ 2)⁻¹ : ℝ) : ℂ) * (t : ℂ) ^ 2) * z := by
          ring
    _ = ((((t : ℂ) ^ 2)⁻¹ * (t : ℂ) ^ 2) : ℂ) * z := by
          rw [Complex.ofReal_inv, Complex.ofReal_pow]
    _ = (1 : ℂ) * z := by
          rw [inv_mul_cancel₀ hpow]
    _ = z := by
          simp

/-- A finite second moment gives the quadratic expansion at zero with coefficients from the first
two moments and a remainder `ε(t) * t^2`, where `ε(t)` tends to zero. The identity holds for every
real `t`. -/
theorem charFun_quadratic_expansion_zero (hμ : MemLp id 2 μ) :
    ∃ ε : ℝ → ℂ,
      Filter.Tendsto ε (𝓝 0) (𝓝 0) ∧
        ∀ t : ℝ,
          charFun μ t =
            1
              + Complex.I * (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ)
              - (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ)
              + ε t * (t : ℂ) ^ 2 := by
  let Q : ℝ → ℂ := fun t ↦
    1
      + Complex.I * (t : ℂ) * ((∫ x, x ∂μ : ℝ) : ℂ)
      - (1 / 2 : ℂ) * (t : ℂ) ^ 2 * ((∫ x, x ^ 2 ∂μ : ℝ) : ℂ)
  let ε : ℝ → ℂ := fun t ↦ ((t ^ 2)⁻¹ : ℝ) • (charFun μ t - Q t)
  refine ⟨ε, ?_, ?_⟩
  · -- Proof comment: the direct Taylor quotient already gives the required remainder function.
    simpa [ε, Q] using tendsto_charFun_quadratic_remainder_div_sq (μ := μ) hμ
  · intro t
    by_cases ht : t = 0
    · subst ht
      -- Proof comment: at `t = 0`, both the quadratic term and the remainder term vanish.
      have hCharZero : charFun μ 0 = (1 : ℂ) := by
        simp [MeasureTheory.charFun_zero]
      simp [ε, Q, hCharZero]
    · -- Proof comment: split off the explicit quadratic polynomial and rewrite the remaining
      -- difference using the nonzero cancellation bridge.
      have hsplit : charFun μ t = Q t + (charFun μ t - Q t) := by
        ring
      have hremainder : charFun μ t - Q t = ε t * (t : ℂ) ^ 2 := by
        simpa [ε] using
          (inv_sq_smul_mul_sq (t := t) (z := charFun μ t - Q t) ht).symm
      have hpointwise : charFun μ t = Q t + ε t * (t : ℂ) ^ 2 := by
        calc
          charFun μ t = Q t + (charFun μ t - Q t) := hsplit
          _ = Q t + ε t * (t : ℂ) ^ 2 := by rw [hremainder]
      simpa [Q] using hpointwise

/-- For a probability measure with all absolute moments finite, the error in truncating the
characteristic-function Taylor sum at `n` terms is bounded by the `n`th absolute moment scaled
by `|h|^n / n!`, where `h` is the increment. -/
theorem norm_charFun_sub_taylor_sum_le (t h : ℝ) (n : ℕ)
    (h_moments : ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k) μ) :
    ‖charFun μ (t + h) -
        Finset.sum (Finset.range n) fun k ↦
          (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
            ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ‖ ≤
      |h| ^ n * (∫ x, |x| ^ n ∂μ) / n.factorial := by
  have hExpIntegrable : Integrable (fun x : ℝ ↦ Complex.exp ((t + h) * x * Complex.I)) μ := by
    -- Proof comment: the oscillatory exponential has constant norm `1`, so it is integrable on
    -- a probability space.
    exact (integrable_const (1 : ℝ)).mono
      (by fun_prop)
      (Filter.Eventually.of_forall fun x => by
        simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I ((t + h) * x)).le)
  have hMomentTermIntegrable (k : ℕ) :
      Integrable (fun x : ℝ ↦ Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k) μ := by
    -- Proof comment: the oscillatory factor has norm `1`, so the moment term is dominated by
    -- `|x|^k`.
    refine Integrable.mono' (h_moments k) ?_ ?_
    · fun_prop
    · filter_upwards with x
      have hnormexp : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
        simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (t * x))
      calc
        ‖Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k‖ =
            ‖Complex.exp (t * x * Complex.I)‖ * ‖(x : ℂ) ^ k‖ := by
              rw [norm_mul]
        _ = 1 * |x| ^ k := by
              rw [hnormexp]
              simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |x| ^ k := by simp
  have hOscillatoryTermIntegrable (k : ℕ) :
      Integrable (fun x : ℝ ↦
        Complex.exp (t * x * Complex.I) *
          (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))) μ := by
    -- Proof comment: rewrite the monomial into the coefficient shape used by the partial sum.
    refine
      (((hMomentTermIntegrable k).const_mul
        (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ))).congr ?_)
    filter_upwards with x
    calc
      (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
          (Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k) =
          Complex.exp (t * x * Complex.I) *
            ((((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) * (x : ℂ) ^ k) := by
              ring
      _ = Complex.exp (t * x * Complex.I) *
          (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)) := by
              rw [← oscillatory_taylor_term_eq (h := h) (x := x) (k := k)]
  have hPolyIntegrable :
      Integrable (fun x : ℝ ↦
        Complex.exp (t * x * Complex.I) *
          ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))) μ := by
    -- Proof comment: each finite Taylor coefficient is integrable, hence so is the truncated sum.
    refine (integrable_finsetSum (Finset.range n) fun k hk ↦ hOscillatoryTermIntegrable k).congr ?_
    filter_upwards with x
    rw [Finset.mul_sum]
  have hExpSplitIntegrable :
      Integrable (fun x : ℝ ↦
        Complex.exp (t * x * Complex.I) * Complex.exp (h * x * Complex.I)) μ := by
    -- Proof comment: rewrite the `(t + h)` phase as a product of the `t` and `h` phases.
    refine hExpIntegrable.congr ?_
    filter_upwards with x
    have hphase : ((t : ℂ) + h) * x * Complex.I = t * x * Complex.I + h * x * Complex.I := by
      ring
    rw [hphase]
    exact Complex.exp_add (t * x * Complex.I) (h * x * Complex.I)
  have hMajorantIntegrable :
      Integrable (fun x : ℝ ↦ (|h| ^ n / n.factorial) * |x| ^ n) μ := by
    -- Proof comment: the moment assumption supplies the integrable majorant after scaling by the
    -- deterministic coefficient.
    exact (h_moments n).const_mul (|h| ^ n / n.factorial)
  have hPointwise :
      ∀ x : ℝ,
        ‖Complex.exp (t * x * Complex.I) *
            (Complex.exp (h * x * Complex.I) -
              ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)))‖ ≤
          (|h| ^ n / n.factorial) * |x| ^ n := by
    intro x
    have hnormexp : ‖Complex.exp (t * x * Complex.I)‖ = 1 := by
      simpa [mul_assoc] using (Complex.norm_exp_ofReal_mul_I (t * x))
    calc
      ‖Complex.exp (t * x * Complex.I) *
          (Complex.exp (h * x * Complex.I) -
            ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)))‖ =
          ‖Complex.exp (t * x * Complex.I)‖ *
            ‖Complex.exp (h * x * Complex.I) -
              ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))‖ := by
              rw [norm_mul]
      _ = 1 *
            ‖Complex.exp (h * x * Complex.I) -
              ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))‖ := by
            rw [hnormexp]
      _ ≤ 1 * ((|h| ^ n / n.factorial) * |x| ^ n) := by
            gcongr
            calc
              ‖Complex.exp (h * x * Complex.I) -
                  ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ))‖
                  ≤ |h * x| ^ n / n.factorial := by
                    simpa using norm_exp_mul_I_sub_taylor_sum_le (t := h * x) (n := n)
              _ = (|h| ^ n / n.factorial) * |x| ^ n := by
                    rw [abs_mul, mul_pow, div_eq_mul_inv]
                    ring
      _ = (|h| ^ n / n.factorial) * |x| ^ n := by
            simp
  have hRemainderIntegrable :
      Integrable (fun x : ℝ ↦
        Complex.exp (t * x * Complex.I) *
          (Complex.exp (h * x * Complex.I) -
            ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)))) μ := by
    -- Proof comment: the remainder is dominated by the integrable factorial-scaled absolute power.
    refine Integrable.mono' hMajorantIntegrable ?_ ?_
    · fun_prop
    · exact Filter.Eventually.of_forall hPointwise
  have hPartialIntegral :
      Finset.sum (Finset.range n) (fun k ↦
        (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
          ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ) =
        ∫ x,
          Complex.exp (t * x * Complex.I) *
            ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)) ∂μ := by
    -- Proof comment: move the finite sum under the integral and normalize each monomial to the
    -- scalar exponential Taylor remainder.
    calc
      Finset.sum (Finset.range n) (fun k ↦
          (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
            ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ) =
          Finset.sum (Finset.range n) fun k ↦
            ∫ x,
              (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
                (Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k) ∂μ := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            simpa [smul_eq_mul] using
              (integral_const_mul
                (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ))
                (f := fun x : ℝ ↦ Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k)).symm
      _ =
          Finset.sum (Finset.range n) fun k ↦
            ∫ x,
              Complex.exp (t * x * Complex.I) *
                (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)) ∂μ := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            congr 1
            ext x
            calc
              (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
                  (Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k) =
                  Complex.exp (t * x * Complex.I) *
                    ((((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) * (x : ℂ) ^ k) := by
                      ring
              _ = Complex.exp (t * x * Complex.I) *
                  (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)) := by
                    rw [← oscillatory_taylor_term_eq (h := h) (x := x) (k := k)]
      _ =
          ∫ x,
            ∑ k ∈ Finset.range n,
              Complex.exp (t * x * Complex.I) *
                (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)) ∂μ := by
            symm
            exact integral_finsetSum (Finset.range n) fun k hk ↦ hOscillatoryTermIntegrable k
      _ =
          ∫ x,
            Complex.exp (t * x * Complex.I) *
              ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)) ∂μ := by
            congr with x
            rw [Finset.mul_sum]
  have hCharIntegral :
      charFun μ (t + h) =
        ∫ x, Complex.exp (t * x * Complex.I) * Complex.exp (h * x * Complex.I) ∂μ := by
    -- Proof comment: split the phase `exp(i(t + h)x)` into the product `exp(itx) exp(ihx)`.
    rw [MeasureTheory.charFun_apply_real]
    congr with x
    have hphase :
        ((t + h : ℝ) : ℂ) * x * Complex.I = t * x * Complex.I + h * x * Complex.I := by
      push_cast
      ring
    rw [hphase]
    exact Complex.exp_add (t * x * Complex.I) (h * x * Complex.I)
  have hRemainderIntegral :
      charFun μ (t + h) -
          Finset.sum (Finset.range n) (fun k ↦
            (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
              ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ) =
        ∫ x,
          Complex.exp (t * x * Complex.I) *
            (Complex.exp (h * x * Complex.I) -
              ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)))
          ∂μ := by
    -- Proof comment: subtract the truncated integral expansion from the split characteristic
    -- function and fold the difference back into one remainder integral.
    rw [hCharIntegral, hPartialIntegral, ← integral_sub hExpSplitIntegrable hPolyIntegrable]
    congr with x
    ring
  calc
    ‖charFun μ (t + h) -
        Finset.sum (Finset.range n) fun k ↦
          (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
            ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ‖ =
        ‖∫ x,
            Complex.exp (t * x * Complex.I) *
              (Complex.exp (h * x * Complex.I) -
                ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)))
            ∂μ‖ := by
          rw [hRemainderIntegral]
    _ ≤
        ∫ x,
          ‖Complex.exp (t * x * Complex.I) *
            (Complex.exp (h * x * Complex.I) -
              ∑ k ∈ Finset.range n, (((((h * x : ℝ) : ℂ) * Complex.I) ^ k) / (k.factorial : ℂ)))‖ ∂μ := by
          exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, (|h| ^ n / n.factorial) * |x| ^ n ∂μ := by
          exact integral_mono_ae hRemainderIntegrable.norm hMajorantIntegrable
            (Filter.Eventually.of_forall hPointwise)
    _ = |h| ^ n * (∫ x, |x| ^ n ∂μ) / n.factorial := by
          rw [integral_const_mul]
          ring

/-- If all absolute moments are finite and the scaled moments `|h|^n E[|X|^n] / n!` tend to zero,
the ordered Taylor partial sums at center `t` and increment `h` converge to the characteristic
function at `t + h`. -/
theorem tendsto_charFun_taylor_sum_of_moment_growth (t h : ℝ)
    (h_moments : ∀ n : ℕ, Integrable (fun x : ℝ ↦ |x| ^ n) μ)
    (h_growth :
      Filter.Tendsto (fun n : ℕ ↦ |h| ^ n * (∫ x, |x| ^ n ∂μ) / n.factorial) Filter.atTop
        (𝓝 0)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Finset.sum (Finset.range n) fun k ↦
          (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
            ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ)
      Filter.atTop (𝓝 (charFun μ (t + h))) := by
  -- Proof comment: combine the integral remainder bound with the assumed decay of
  -- `|h|^n E[|X|^n] / n!`.
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) ?_ h_growth
  intro n
  simpa [norm_sub_rev] using
    norm_charFun_sub_taylor_sum_le (μ := μ) t h n h_moments

/-- If `exp |h * x|` is integrable against a real probability measure, the ordered Taylor
partial sums at center `t` and increment `h` converge to the characteristic function at `t + h`. -/
theorem tendsto_charFun_taylor_sum_of_integrable_exp_abs (t h : ℝ)
    (h_exp : Integrable (fun x : ℝ ↦ Real.exp |h * x|) μ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Finset.sum (Finset.range n) fun k ↦
          (((Complex.I * (h : ℂ)) ^ k) / (k.factorial : ℂ)) *
            ∫ x, Complex.exp (t * x * Complex.I) * (x : ℂ) ^ k ∂μ)
      Filter.atTop (𝓝 (charFun μ (t + h))) := by
  by_cases hh : h = 0
  · -- Proof comment: when `h = 0`, all higher-order coefficients vanish, so the partial sums are
    -- eventually constant and equal to `charFun μ t`.
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    rw [hh]
    rw [Finset.sum_eq_single 0]
    · simp [MeasureTheory.charFun_apply_real]
    · intro k hk hk0
      simp [hk0]
    · intro h0
      exact (h0 (Finset.mem_range.mpr hn_pos)).elim
  · -- Proof comment: in the nonzero branch, exponential integrability provides both the moments
    -- and the growth hypothesis needed for item (iii).
    obtain ⟨h_moments, h_growth⟩ :=
      ProbabilityTheory.integrable_abs_pow_and_tendsto_scaled_moment_of_exp_abs (μ := μ) h hh h_exp
    exact tendsto_charFun_taylor_sum_of_moment_growth (μ := μ) t h h_moments h_growth

end MeasureTheory
