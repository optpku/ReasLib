/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import ReasLib.Algebra.BigOperators.MultisetProducts
public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ReasLib.Analysis.Calculus.Deriv.AffineProduct
public import ReasLib.Analysis.SpecialFunctions.QuadraticPowers
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import ReasLib.Analysis.Complex.AffineNorm
import ReasLib.Analysis.Complex.ReciprocalSums
import ReasLib.Analysis.Complex.UnitDisk
import ReasLib.Analysis.MeanInequalities
import ReasLib.Analysis.Normed.MultisetProducts
import ReasLib.Analysis.Normed.MultisetProducts.Weighted

/-!
# Origin inequalities in the classical Sendov reduction

A quadratic-mean bound controls the remainder in the derivative of the product
of the origin factors. Integrating the centered derivative gives a triangle inequality,
which yields a bound in terms of the real centroid coordinate and the weighted
quadratic integral under the signed product identities.
-/

public section

namespace Sendov.Classical

open MeasureTheory

/-- For `n - 1` points in the closed unit disk whose real parts average to `x`,
the sum of `‖1 - a t v‖²` is at most `(n-1) β(t)`, where `β(t) = 1 - 2 a x t + a² t²`. -/
theorem sum_norm_sq_one_sub_le {n : ℕ} {a x t : ℝ} {q : Multiset ℂ}
    (hqcard : q.card = n - 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1) (hn : 1 ≤ n)
    (hx : (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x) :
    (q.map (fun v => ‖1 - (a : ℂ) * (t : ℂ) * v‖ ^ 2)).sum
      ≤ ((n : ℝ) - 1) * Real.normalizedQuadratic (a * x) (a ^ 2) t := by
  have hNcast : (q.card : ℝ) = (n : ℝ) - 1 := by
    rw [hqcard, Nat.cast_sub hn, Nat.cast_one]
  have hcast (v : ℂ) : 1 - (a : ℂ) * (t : ℂ) * v = (↑(1 : ℝ) : ℂ) + (↑(-(a * t)) : ℂ) * v := by
    push_cast
    ring
  simp only [hcast]
  rw [Complex.sum_norm_sq_split, hx, ← hNcast]
  have hsum := mul_le_mul_of_nonneg_left (Complex.sum_norm_sq_le_card q hq1) (sq_nonneg (-(a * t)))
  simp only [Real.normalizedQuadratic]
  nlinarith only [hsum]

/-- Maclaurin's inequality, Cauchy–Schwarz and the quadratic mean bound the sum
of the products omitting one affine factor norm by `(n-1) β(t)^((n-2)/2)`.
For the nonempty multiset of unit-disk points, `β(t)` is nonnegative because
it dominates the mean square of the factor norms. -/
theorem sumEraseProd_norm_le {n : ℕ} (hn : 2 ≤ n) {a x t : ℝ} {q : Multiset ℂ}
    (hqcard : q.card = n - 1) (hq0 : q ≠ 0) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hx : (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x) :
    (q.map (fun v => ‖1 - (a : ℂ) * (t : ℂ) * v‖)).sumEraseProd
      ≤ ((n : ℝ) - 1) * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2) := by
  let b := q.map (fun v => ‖1 - (a : ℂ) * (t : ℂ) * v‖)
  have hb0 : b ≠ 0 := by simpa [b] using hq0
  have hcard : (b.card : ℝ) = (n : ℝ) - 1 := by
    rw [show b.card = q.card from Multiset.card_map _ q, hqcard, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one]
  have hN : (0 : ℝ) < b.card := by
    exact_mod_cast Multiset.card_pos.mpr hb0
  have hb : ∀ u ∈ b, 0 ≤ u := by
    intro u hu
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hu
    exact norm_nonneg _
  have hmean : (b.map (fun u => u ^ 2)).sum / (b.card : ℝ)
      ≤ Real.normalizedQuadratic (a * x) (a ^ 2) t := by
    rw [div_le_iff₀ hN, hcard, mul_comm]
    simpa only [b, Multiset.map_map, Function.comp_def] using
      sum_norm_sq_one_sub_le (a := a) (t := t) hqcard hq1 (by omega) hx
  have hmean0 : 0 ≤ (b.map (fun u => u ^ 2)).sum / (b.card : ℝ) := by
    refine div_nonneg (Multiset.sum_nonneg ?_) hN.le
    intro u hu
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hu
    exact sq_nonneg v
  have hexp : 0 ≤ ((b.card : ℝ) - 1) / 2 := by
    have hc : (1 : ℝ) ≤ b.card := by exact_mod_cast Multiset.card_pos.mpr hb0
    linarith
  change b.sumEraseProd ≤ _
  refine (Multiset.sumEraseProd_le_meanSquare b hb hb0).trans ?_
  have hpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmean0 hmean hexp) hN.le
  have he : ((b.card : ℝ) - 1) / 2 = ((n : ℝ) - 2) / 2 := by
    rw [hcard]
    ring
  calc
    _ ≤ (b.card : ℝ) * Real.normalizedQuadratic (a * x) (a ^ 2) t ^
        (((b.card : ℝ) - 1) / 2) := hpow
    _ = _ := by rw [he, hcard]

/-- Splitting the derivative sum into its main term and its residual:
`∑ⱼ qⱼ ∏_{k≠j}(1-atq_k) = (∑ⱼ qⱼ) F(t) + a t ∑ⱼ qⱼ² ∏_{k≠j}(1-atq_k)`, since
`1 - (1 - a t qⱼ) = a t qⱼ`. -/
private lemma sumEraseProdWeighted_id_eq (a t : ℝ) : ∀ (q : Multiset ℂ),
    Multiset.sumEraseProdWeighted q id (fun v => 1 - (a : ℂ) * (t : ℂ) * v)
      = q.sum * Complex.affineProd a q t
        + (a : ℂ) * (t : ℂ) * Multiset.sumEraseProdWeighted q (fun v => v ^ 2)
            (fun v => 1 - (a : ℂ) * (t : ℂ) * v) := by
  intro q
  induction q using Multiset.induction_on with
  | empty => simp [Complex.affineProd]
  | cons v r ih =>
    rw [Multiset.sumEraseProdWeighted_cons, Multiset.sumEraseProdWeighted_cons, ih, Multiset.sum_cons]
    simp only [Complex.affineProd, Multiset.map_cons, Multiset.prod_cons, id]
    ring

/-- For a nonempty multiset of `n - 1` points in the closed unit disk with centroid
`x + iy`, and nonnegative scale `a` and parameter `t`, the centered derivative satisfies
`‖F'(t) + (n-1) a (x+iy) F(t)‖ ≤ a² t (n-1) β(t)^{(n-2)/2}`, where
`β(t) = 1 - 2 a x t + a² t²`. -/
theorem norm_deriv_add_le {n : ℕ} (hn : 2 ≤ n) {a x y t : ℝ} {q : Multiset ℂ}
    (hqcard : q.card = n - 1) (hq0 : q ≠ 0) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (ha0 : 0 ≤ a) (ht0 : 0 ≤ t)
    (hx : (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x)
    (hsum : q.sum = (((n : ℝ) - 1) : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) :
    ‖(-(a : ℂ) * Multiset.sumEraseProdWeighted q id (fun v => 1 - (a : ℂ) * (t : ℂ) * v))
        + (((n : ℝ) - 1) : ℂ) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.affineProd a q t‖
      ≤ a ^ 2 * t * ((n : ℝ) - 1) * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2) := by
  set S : ℂ := Multiset.sumEraseProdWeighted q (fun v => v ^ 2)
    (fun v => 1 - (a : ℂ) * (t : ℂ) * v) with hS
  have hmain : (-(a : ℂ) * Multiset.sumEraseProdWeighted q id (fun v => 1 - (a : ℂ) * (t : ℂ) * v))
      + (((n : ℝ) - 1) : ℂ) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.affineProd a q t
      = -((a : ℂ) ^ 2 * (t : ℂ)) * S := by
    rw [sumEraseProdWeighted_id_eq, hsum, ← hS]
    ring
  rw [hmain, norm_mul]
  have hnorm : ‖-((a : ℂ) ^ 2 * (t : ℂ))‖ = a ^ 2 * t := by
    simp [abs_of_nonneg ha0, abs_of_nonneg ht0]
  rw [hnorm]
  have hSle : ‖S‖ ≤
      (q.map (fun v => ‖1 - (a : ℂ) * (t : ℂ) * v‖)).sumEraseProd := by
    rw [hS]
    refine Multiset.norm_sumEraseProdWeighted_le _ _ q ?_
    intro v hv
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg v) (hq1 v hv)
  have hbd := sumEraseProd_norm_le (a := a) (x := x) (t := t) hn hqcard hq0 hq1 hx
  have hfac : (0 : ℝ) ≤ a ^ 2 * t := mul_nonneg (pow_nonneg ha0 2) ht0
  calc a ^ 2 * t * ‖S‖
      ≤ a ^ 2 * t * (((n : ℝ) - 1) * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) :=
        mul_le_mul_of_nonneg_left (hSle.trans hbd) hfac
    _ = a ^ 2 * t * ((n : ℝ) - 1) * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2) := by ring

private lemma continuous_sumEraseProdWeighted (a : ℝ) (g : ℂ → ℂ) : ∀ (q : Multiset ℂ),
    Continuous fun t : ℝ => Multiset.sumEraseProdWeighted q g (fun v => 1 - (a : ℂ) * (t : ℂ) * v) := by
  intro q
  induction q using Multiset.induction_on with
  | empty =>
    simp only [Multiset.sumEraseProdWeighted_zero]
    exact continuous_const
  | cons v r ih =>
    simp only [Multiset.sumEraseProdWeighted_cons]
    have hprod : Continuous fun t : ℝ => (r.map (fun v => 1 - (a : ℂ) * (t : ℂ) * v)).prod :=
      Complex.continuous_affineProd a r
    exact (continuous_const.mul hprod).add
      ((by fun_prop : Continuous fun t : ℝ => 1 - (a : ℂ) * (t : ℂ) * v).mul ih)

/-- For `n - 1` points in the closed unit disk with mean `x + iy` and nonnegative scale
`a`, the norm of `F(1) + (n-1)a(x+iy) ∫₀¹ F` plus the integrated quadratic error
bounds one from above. This follows by integrating the centered derivative estimate
and using `F(0) = 1`. -/
theorem one_le_tri {n : ℕ} (hn : 2 ≤ n) {a x y : ℝ} {q : Multiset ℂ}
    (hqcard : q.card = n - 1) (hq0 : q ≠ 0) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1) (ha0 : 0 ≤ a)
    (hx : (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x)
    (hsum : q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * Complex.I)) :
    1 ≤ ‖Complex.affineProd a q 1 + ((n : ℂ) - 1) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)
            * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t‖
        + a ^ 2 * ((n : ℝ) - 1)
            * ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2) := by
  set c : ℂ := ((n : ℂ) - 1) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) with hc
  set D : ℝ → ℂ := fun t => -(a : ℂ) *
    Multiset.sumEraseProdWeighted q id (fun v => 1 - (a : ℂ) * (t : ℂ) * v) with hDdef
  have hDcont : Continuous D := by
    rw [hDdef]
    exact continuous_const.mul (continuous_sumEraseProdWeighted a id q)
  have hFcont : Continuous (Complex.affineProd a q) := Complex.continuous_affineProd a q
  have hDint : IntervalIntegrable D MeasureTheory.volume 0 1 := hDcont.intervalIntegrable _ _
  have hFint : IntervalIntegrable (Complex.affineProd a q) MeasureTheory.volume 0 1 :=
    hFcont.intervalIntegrable _ _
  have hFTC : ∫ t in (0 : ℝ)..1, D t = Complex.affineProd a q 1 - Complex.affineProd a q 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => Complex.hasDerivAt_affineProd a t q) hDint
  -- the exact identity behind the triangle inequality
  have hG : ∫ t in (0 : ℝ)..1, (D t + c * Complex.affineProd a q t)
      = (Complex.affineProd a q 1 - 1) + c * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t := by
    rw [intervalIntegral.integral_add hDint (hFint.const_mul c), hFTC, Complex.affineProd_zero,
      intervalIntegral.integral_const_mul]
  have hkey : (1 : ℂ) = (Complex.affineProd a q 1 + c * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t)
      - ∫ t in (0 : ℝ)..1, (D t + c * Complex.affineProd a q t) := by
    rw [hG]; ring
  -- the pointwise bound, integrated
  have hexp : (0 : ℝ) ≤ ((n : ℝ) - 2) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hRcont : Continuous fun t : ℝ =>
      a ^ 2 * ((n : ℝ) - 1) * (t ^ 1 * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) :=
    continuous_const.mul (Real.continuous_pow_mul_normalizedQuadratic_rpow (a * x) (a ^ 2) 1 hexp)
  have hGnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖D t + c * Complex.affineProd a q t‖
      ≤ a ^ 2 * ((n : ℝ) - 1) * (t ^ 1 * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) := by
    intro t ht
    have h := norm_deriv_add_le (t := t) (y := y) hn hqcard hq0 hq1 ha0 ht.1 hx (by
      simpa only [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one] using hsum)
    rw [Complex.ofReal_natCast] at h
    rw [hDdef, hc]
    refine h.trans_eq ?_
    ring
  have hint : ‖∫ t in (0 : ℝ)..1, (D t + c * Complex.affineProd a q t)‖
      ≤ a ^ 2 * ((n : ℝ) - 1)
          * ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
    have hni : IntervalIntegrable (fun t : ℝ => ‖D t + c * Complex.affineProd a q t‖)
        MeasureTheory.volume 0 1 :=
      (hDcont.add (continuous_const.mul hFcont)).norm.intervalIntegrable _ _
    have hri : IntervalIntegrable (fun t : ℝ =>
        a ^ 2 * ((n : ℝ) - 1) * (t ^ 1 * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)))
        MeasureTheory.volume 0 1 := hRcont.intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hni hri hGnorm
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    simp
  -- assemble
  have hnorm1 : ‖(1 : ℂ)‖ ≤ ‖Complex.affineProd a q 1 + c * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t‖
      + ‖∫ t in (0 : ℝ)..1, (D t + c * Complex.affineProd a q t)‖ := by
    conv_lhs => rw [hkey]
    exact norm_sub_le _ _
  rw [norm_one] at hnorm1
  linarith [hnorm1, hint]

open Complex (I)

private lemma sum_norm_le_card (q : Multiset ℂ) (hq : ∀ v ∈ q, ‖v‖ ≤ 1) :
    (q.map (fun v => ‖v‖)).sum ≤ (q.card : ℝ) := by
  have h := Multiset.sum_le_card_nsmul (q.map (fun v => ‖v‖)) (1 : ℝ) (by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hr
    exact hq v hv)
  simpa only [Multiset.card_map, nsmul_eq_mul, mul_one] using h

/-- If `w` has positive real part `s` and imaginary part `t`, the bound
`‖w‖ ≤ s + t²/(2s)` follows from the square of `‖w‖ - s`. -/
private lemma norm_mul_two_re_le {w : ℂ} (_hs : 0 < w.re) :
    ‖w‖ * (2 * w.re) ≤ 2 * w.re ^ 2 + w.im ^ 2 := by
  nlinarith only [Complex.sq_norm_sub_sq_re w, sq_nonneg (‖w‖ - w.re)]

/-- The complex coefficient `a²(n-1) + 1 - a(x+iy)` of the product of the two multisets. -/
@[expose] noncomputable def originCoeff (n : ℕ) (a x y : ℝ) : ℂ :=
  (a : ℂ) ^ 2 * ((n : ℂ) - 1) + 1 - (a : ℂ) * ((x : ℂ) + (y : ℂ) * I)

/-- The coefficient is the sum of `a²(n-1) + 1 - ax` and `(-ay)i`. -/
lemma originCoeff_eq (n : ℕ) (a x y : ℝ) :
    originCoeff n a x y = ((a ^ 2 * ((n : ℝ) - 1) + 1 - a * x : ℝ) : ℂ)
      + ((-(a * y) : ℝ) : ℂ) * I := by
  simp only [originCoeff]
  push_cast
  ring

/-- The real part of the coefficient is `a²(n-1) + 1 - ax`. -/
lemma originCoeff_re (n : ℕ) (a x y : ℝ) :
    (originCoeff n a x y).re = a ^ 2 * ((n : ℝ) - 1) + 1 - a * x := by
  rw [originCoeff_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The imaginary part of the coefficient is `-ay`. -/
lemma originCoeff_im (n : ℕ) (a x y : ℝ) : (originCoeff n a x y).im = -(a * y) := by
  rw [originCoeff_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- For `n ≥ 5`, `a > 0` and `x ≤ 1`, the coefficient norm is at least `2an/(n-1)`.
Its real part gives the same lower bound because the quadratic
`(n-1)²a² - (3n-1)a + (n-1)` has negative discriminant. -/
theorem two_mul_div_le_norm_originCoeff {n : ℕ} (hn : 5 ≤ n) {a x y : ℝ} (ha0 : 0 < a) (hx : x ≤ 1) :
    2 * a * (n : ℝ) / ((n : ℝ) - 1) ≤ ‖originCoeff n a x y‖ := by
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hu : (0 : ℝ) ≤ (n : ℝ) - 5 := by linarith
  have hdisc : 0 < 4 * ((n : ℝ) - 1) ^ 3 - (3 * (n : ℝ) - 1) ^ 2 := by
    nlinarith [hu, sq_nonneg ((n : ℝ) - 5), mul_nonneg (mul_nonneg hu hu) hu]
  have hquad : 0 < ((n : ℝ) - 1) ^ 2 * a ^ 2 - (3 * (n : ℝ) - 1) * a + ((n : ℝ) - 1) := by
    nlinarith [sq_nonneg (2 * ((n : ℝ) - 1) ^ 2 * a - (3 * (n : ℝ) - 1)), hdisc,
      mul_pos hn1 hn1]
  have hre : 2 * a * (n : ℝ) / ((n : ℝ) - 1) ≤ (originCoeff n a x y).re := by
    rw [originCoeff_re, div_le_iff₀ hn1]
    nlinarith [hquad, mul_nonneg (mul_nonneg (le_of_lt ha0) (sub_nonneg.2 hx)) (le_of_lt hn1)]
  exact hre.trans (Complex.re_le_norm _)

/-- For `P ≤ 1` and `K ≥ 2c ≥ 0`, the difference `K - P K - c(1-P²)` is nonnegative
by the factorization `(1-P)(K - c(1+P))`. -/
private lemma collapse_J {K c P : ℝ} (hP1 : P ≤ 1) (hc0 : 0 ≤ c) (hcK : 2 * c ≤ K) :
    P * K + c * (1 - P ^ 2) ≤ K := by
  have hfac : 0 ≤ (1 - P) * (K - c * (1 + P)) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith [hc0, hP1, hcK]
  nlinarith [hfac]

/-- When `0 < a < 1`, `n > 1`, `x ≤ 1` and `y² ≤ 1 - x²`, the coefficient norm is
bounded by its real part plus `(1 - x²)/(2(n-1))`. The real part is at least `a²(n-1)`. -/
private lemma norm_originCoeff_le {n : ℕ} {a x y : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hn1 : (0 : ℝ) < (n : ℝ) - 1) (hxle : x ≤ 1) (hy2 : y ^ 2 ≤ 1 - x ^ 2) :
    ‖originCoeff n a x y‖
      ≤ a ^ 2 * ((n : ℝ) - 1) + 1 - a * x + (1 - x ^ 2) / (2 * ((n : ℝ) - 1)) := by
  have hax : a * x ≤ a := mul_le_of_le_one_right (le_of_lt ha0) hxle
  have ha2 : (0 : ℝ) < a ^ 2 * ((n : ℝ) - 1) := by positivity
  have hslow : a ^ 2 * ((n : ℝ) - 1) ≤ a ^ 2 * ((n : ℝ) - 1) + 1 - a * x := by linarith
  have hpos : 0 < (originCoeff n a x y).re := by rw [originCoeff_re]; linarith
  have hs : (0 : ℝ) < 2 * (a ^ 2 * ((n : ℝ) - 1) + 1 - a * x) := by linarith
  have hden : (0 : ℝ) < 2 * ((n : ℝ) - 1) := by linarith
  have h := norm_mul_two_re_le hpos
  rw [originCoeff_re, originCoeff_im] at h
  have hmain : ‖originCoeff n a x y‖
      ≤ (a ^ 2 * ((n : ℝ) - 1) + 1 - a * x)
        + a ^ 2 * y ^ 2 / (2 * (a ^ 2 * ((n : ℝ) - 1) + 1 - a * x)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hs]
    nlinarith [h]
  have htail : a ^ 2 * y ^ 2 / (2 * (a ^ 2 * ((n : ℝ) - 1) + 1 - a * x))
      ≤ (1 - x ^ 2) / (2 * ((n : ℝ) - 1)) := by
    rw [div_le_div_iff₀ hs hden]
    nlinarith [hy2, hslow, ha2, sq_nonneg y, hn1]
  linarith [hmain, htail]

/-- For `n ≥ 2`, if `x + iy` is the centroid of `n-1` points in the closed unit disk,
the sum of their real parts is `(n-1)x` and the centroid satisfies `x² + y² ≤ 1`. -/
lemma xy_bounds {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} {q : Multiset ℂ}
    (hqcard : q.card = n - 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hxy : q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * I)) :
    (q.map (fun v => v.re)).sum = ((n : ℝ) - 1) * x ∧ x ^ 2 + y ^ 2 ≤ 1 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnc : ‖((n : ℂ) - 1)‖ = (n : ℝ) - 1 := by
    have hc : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt hn1)]
  have hqcardR : ((q.card : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [hqcard]
    push_cast [Nat.cast_sub (by omega : (1 : ℕ) ≤ n)]
    ring
  refine ⟨?_, ?_⟩
  · have hc : ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * I)
        = ((((n : ℝ) - 1) * x : ℝ) : ℂ) + ((((n : ℝ) - 1) * y : ℝ) : ℂ) * I := by
      push_cast; ring
    calc
      (q.map (fun v => v.re)).sum = q.sum.re :=
        (map_multiset_sum Complex.reAddGroupHom q).symm
      _ = _ := by rw [hxy, hc]; simp
  · have hxynorm : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have h2 := norm_multiset_sum_le q
    have h3 := sum_norm_le_card q hq1
    rw [hqcardR] at h3
    have h1 : ‖q.sum‖ ≤ (n : ℝ) - 1 := h2.trans h3
    rw [hxy, norm_mul, hnc] at h1
    have h4 : ‖(x : ℂ) + (y : ℂ) * I‖ ≤ 1 := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [h1, hn1]
    nlinarith [hxynorm, h4, norm_nonneg ((x : ℂ) + (y : ℂ) * I)]

/-- For `n ≥ 5` and `0 < a < 1`, the centroid and the two signed product identities
for the unit-disk multisets give an upper bound on `2α + ax`, with
`α = M n (1 - a²)/2`. The signed identities and the weighted erasure-sum estimate
bound the centered affine product. The lower bound on the coefficient norm absorbs
the product defect, and the centroid disk bound eliminates the imaginary coordinate. -/
theorem origin_exact {n : ℕ} (hn : 5 ≤ n) {a x y α : ℝ} {z q : Multiset ℂ}
    (ha0 : 0 < a) (ha1 : a < 1)
    (hqcard : q.card = n - 1) (hq0 : q ≠ 0)
    (hz1 : ∀ w ∈ z, ‖w‖ ≤ 1) (hq1 : ∀ v ∈ q, ‖v‖ ≤ 1)
    (hxy : q.sum = ((n : ℂ) - 1) * ((x : ℂ) + (y : ℂ) * I))
    (hcent : ((n : ℂ) - 1) * ((a : ℂ) + z.sum) = (n : ℂ) * (q.map (fun v => (a : ℂ) - v⁻¹)).sum)
    (hfirst : (n : ℂ) * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t = (-1) ^ (n - 1) * q.prod * z.prod)
    (hsecond : (n : ℂ) * (q.map (fun v => 1 - (a : ℂ) * v)).prod
      = (-1) ^ (n - 1) * q.prod * (z.prod + (a : ℂ) * Multiset.sumEraseProd z))
    (hα : α = M n * (1 - a ^ 2) / 2) :
    2 * α + a * x ≤ (1 - x ^ 2) / (2 * M n)
      + a ^ 2 * n * M n *
        ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2) := by
  have hn2 : 2 ≤ n := by omega
  have hnR : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hxre, hx2⟩ := xy_bounds hn2 hqcard hq1 hxy
  have hxle : x ≤ 1 := by nlinarith [hx2, sq_nonneg y]
  have htri := one_le_tri hn2 hqcard hq0 hq1 (le_of_lt ha0) hxre hxy
  have hJ := Complex.norm_mul_sumEraseProd_sub_le_of_centroid hn2 hqcard hz1 hq1 hcent hxy
  -- Combine the two signed identities.
  have hF1 : Complex.affineProd a q 1 = (q.map (fun v => 1 - (a : ℂ) * v)).prod := by
    simp only [Complex.affineProd, Complex.ofReal_one, mul_one]
  have hsecond' : (n : ℂ) * Complex.affineProd a q 1
      = (-1) ^ (n - 1) * q.prod * (z.prod + (a : ℂ) * Multiset.sumEraseProd z) := by
    rw [hF1]; exact hsecond
  have hf1aq : (n : ℂ) * (Complex.affineProd a q 1
        + ((n : ℂ) - 1) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * I) * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t)
      = (-1) ^ (n - 1) * ((q.prod * z.prod) * originCoeff n a x y
        + (a : ℂ) * (q.prod * Multiset.sumEraseProd z
            - ((a : ℂ) * ((n : ℂ) - 1) - (n : ℂ) * ((x : ℂ) + (y : ℂ) * I))
              * (q.prod * z.prod))) := by
    simp only [originCoeff]
    linear_combination hsecond' + ((n : ℂ) - 1) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * I) * hfirst
  -- Bound the norm using the weighted erasure-sum defect.
  have hsign : ‖((-1 : ℂ)) ^ (n - 1)‖ = 1 := by
    rw [norm_pow, norm_neg, norm_one, one_pow]
  have hnn : ‖(n : ℂ)‖ = (n : ℝ) := by simp
  have hana : ‖(a : ℂ)‖ = a := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_of_lt ha0)]
  have hPJ0 : (0 : ℝ) ≤ ‖q.prod‖ * ‖z.prod‖ := by positivity
  have hPJ1 : ‖q.prod‖ * ‖z.prod‖ ≤ 1 := by
    have h1 : ‖q.prod‖ ≤ 1 := Multiset.norm_prod_le_one q hq1
    have h2 : ‖z.prod‖ ≤ 1 := Multiset.norm_prod_le_one z hz1
    nlinarith [norm_nonneg q.prod, norm_nonneg z.prod]
  have hstep1 : (n : ℝ) * ‖Complex.affineProd a q 1
        + ((n : ℂ) - 1) * (a : ℂ) * ((x : ℂ) + (y : ℂ) * I) * ∫ t in (0 : ℝ)..1, Complex.affineProd a q t‖
      ≤ ‖q.prod‖ * ‖z.prod‖ * ‖originCoeff n a x y‖
        + a * ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (‖q.prod‖ * ‖z.prod‖) ^ 2) := by
    have h := congrArg norm hf1aq
    rw [norm_mul, hnn, norm_mul, hsign, one_mul] at h
    rw [h]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, hana]
    have hmul := mul_le_mul_of_nonneg_left hJ (le_of_lt ha0)
    linarith [hmul]
  -- Absorb the defect using the lower bound on the coefficient norm.
  have hgrow := two_mul_div_le_norm_originCoeff (n := n) hn (a := a) (x := x) (y := y) ha0 hxle
  have hcoll : ‖q.prod‖ * ‖z.prod‖ * ‖originCoeff n a x y‖
      + a * ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (‖q.prod‖ * ‖z.prod‖) ^ 2)
      ≤ ‖originCoeff n a x y‖ := by
    have hc : 2 * (a * ((n : ℝ) / ((n : ℝ) - 1))) ≤ ‖originCoeff n a x y‖ := by
      have he : 2 * (a * ((n : ℝ) / ((n : ℝ) - 1))) = 2 * a * (n : ℝ) / ((n : ℝ) - 1) := by ring
      rw [he]; exact hgrow
    have hcnn : (0 : ℝ) ≤ a * ((n : ℝ) / ((n : ℝ) - 1)) := by positivity
    exact collapse_J hPJ1 hcnn hc
  have htri3 : (n : ℝ) ≤ ‖originCoeff n a x y‖
      + (n : ℝ) * (a ^ 2 * ((n : ℝ) - 1)
        * ∫ t in (0 : ℝ)..1, t * Real.normalizedQuadratic (a * x) (a ^ 2) t ^ (((n : ℝ) - 2) / 2)) := by
    have h := mul_le_mul_of_nonneg_left htri (le_of_lt hnpos)
    linarith [h, hstep1, hcoll]
  -- Eliminate the imaginary coordinate.
  have hWle := norm_originCoeff_le (n := n) (y := y) ha0 ha1 hn1 hxle (by linarith [hx2])
  simp only [M] at hα ⊢
  linarith [htri3, hWle, hα]

end Sendov.Classical
