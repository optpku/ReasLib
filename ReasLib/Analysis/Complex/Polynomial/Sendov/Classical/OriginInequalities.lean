/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ReasLib.Analysis.Calculus.Deriv.AffineProduct
public import ReasLib.Analysis.SpecialFunctions.QuadraticPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import ReasLib.Analysis.Complex.AffineNorm
import ReasLib.Analysis.Complex.UnitDisk
import ReasLib.Analysis.MeanInequalities
import ReasLib.Analysis.Normed.MultisetProducts.Weighted

/-!
# Origin inequalities in the classical Sendov reduction

A quadratic-mean bound controls the remainder in the derivative of the product
of the origin factors. Integrating the centered derivative gives the triangle inequality.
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

end Sendov.Classical
