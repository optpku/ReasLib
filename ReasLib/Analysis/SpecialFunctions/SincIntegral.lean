/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.MeasureTheory.Integral.Improper
public import ReasLib.MeasureTheory.Integral.Abel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.IntegralCharFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Continuity
public import Mathlib.Tactic.GCongr

/-!
# The improper sinc integral

The improper integral of `Real.sinc` over the real line converges conditionally
to `π`. A tail estimate proves convergence, and the value follows from the
exponentially damped half-line integral, which equals `arctan (1 / a)` for
positive damping parameter `a`. The absolute integral diverges.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 5.5.
-/

public section

open Set Filter Real
open scoped BigOperators

/-- Tail bound for the Real.sinc primitive on positive intervals. -/
lemma Real.abs_integral_sinc_le {s t : ℝ} (hs : (1 : ℝ) ≤ s) (hst : s ≤ t) :
    |∫ x in s..t, Real.sinc x| ≤ 3 / s := by
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
  have h_nozero : ∀ x ∈ Set.uIcc s t, x ≠ 0 := by
    intro x hx
    have hx' : x ∈ Set.Icc s t := by simpa [Set.uIcc_of_le hst] using hx
    exact ne_of_gt (lt_of_lt_of_le hs_pos hx'.1)
  have hu :
      ∀ x ∈ Set.uIcc s t, HasDerivAt (fun y : ℝ => y⁻¹) (-((x ^ 2)⁻¹)) x := by
    intro x hx
    simpa [pow_two, sq] using (hasDerivAt_inv (h_nozero x hx))
  have hv :
      ∀ x ∈ Set.uIcc s t, HasDerivAt (fun y : ℝ => -Real.cos y) (Real.sin x) x := by
    intro x hx
    simpa only [Pi.neg_def, neg_neg] using (hasDerivAt_cos x).neg
  have huInt :
      IntervalIntegrable (fun x : ℝ => -((x ^ 2)⁻¹)) MeasureTheory.volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((continuousOn_id.pow 2).inv₀ ?_).neg
    intro x hx
    exact pow_ne_zero 2 (h_nozero x hx)
  have hvInt :
      IntervalIntegrable (fun x : ℝ => Real.sin x) MeasureTheory.volume s t := by
    exact Real.continuous_sin.intervalIntegrable s t
  have hparts :
      ∫ x in s..t, x⁻¹ * Real.sin x
        = t⁻¹ * (-Real.cos t) - s⁻¹ * (-Real.cos s)
          - ∫ x in s..t, -((x ^ 2)⁻¹) * (-Real.cos x) := by
    simpa using intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv huInt hvInt
  have hsinc_eq :
      ∫ x in s..t, Real.sinc x = ∫ x in s..t, x⁻¹ * Real.sin x := by
    refine intervalIntegral.integral_congr ?_
    intro x hx
    have hxne : x ≠ 0 := h_nozero x hx
    simp [Real.sinc, hxne, div_eq_mul_inv, mul_comm]
  have h_inv_sq_int :
      ∫ x in s..t, (x ^ 2)⁻¹ = s⁻¹ - t⁻¹ := by
    have hz : (0 : ℝ) ∉ Set.uIcc s t := Set.notMem_uIcc_of_lt hs_pos ht_pos
    have h_rpow0 :
        ∫ x in s..t, x ^ (-2 : ℝ)
          = (t ^ ((-2 : ℝ) + 1) - s ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) := by
      have hcond : (-1 : ℝ) < (-2 : ℝ) ∨ ((-2 : ℝ) ≠ (-1 : ℝ) ∧ (0 : ℝ) ∉ Set.uIcc s t) := by
        right
        exact ⟨by norm_num, hz⟩
      simpa using (integral_rpow (a := s) (b := t) (r := (-2 : ℝ)) hcond)
    have h_rpow :
        ∫ x in s..t, (x ^ 2)⁻¹ = (t ^ (-1 : ℝ) - s ^ (-1 : ℝ)) / (-1 : ℝ) := by
      have hm : ((-2 : ℝ) + 1) = (-1 : ℝ) := by norm_num
      have hpow (x : ℝ) : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
        rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two, inv_pow]
      simpa only [hm, hpow] using h_rpow0
    calc
      ∫ x in s..t, (x ^ 2)⁻¹ = (t ^ (-1 : ℝ) - s ^ (-1 : ℝ)) / (-1 : ℝ) := h_rpow
      _ = s⁻¹ - t⁻¹ := by
        ring_nf
        simp [Real.rpow_neg_one]
        ring
  have h_term1 :
      |t⁻¹ * (-Real.cos t)| ≤ t⁻¹ := by
    have ht_inv_nonneg : 0 ≤ t⁻¹ := inv_nonneg.mpr ht_pos.le
    calc
      |t⁻¹ * (-Real.cos t)| = |t⁻¹| * |Real.cos t| := by simp [abs_mul]
      _ ≤ |t⁻¹| * 1 := by gcongr; exact abs_cos_le_one t
      _ = t⁻¹ := by simp [abs_of_nonneg ht_inv_nonneg]
  have h_term2 :
      |s⁻¹ * (-Real.cos s)| ≤ s⁻¹ := by
    have hs_inv_nonneg : 0 ≤ s⁻¹ := inv_nonneg.mpr hs_pos.le
    calc
      |s⁻¹ * (-Real.cos s)| = |s⁻¹| * |Real.cos s| := by simp [abs_mul]
      _ ≤ |s⁻¹| * 1 := by gcongr; exact abs_cos_le_one s
      _ = s⁻¹ := by simp [abs_of_nonneg hs_inv_nonneg]
  have h_rem_int :
      |∫ x in s..t, -((x ^ 2)⁻¹) * (-Real.cos x)| ≤ ∫ x in s..t, (x ^ 2)⁻¹ := by
    have h_int_abs :
        IntervalIntegrable (fun x : ℝ => |(-((x ^ 2)⁻¹) * (-Real.cos x))|) MeasureTheory.volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ((((continuousOn_id.pow 2).inv₀ ?_).neg.mul (Real.continuous_cos.continuousOn.neg)).abs)
      intro x hx
      exact pow_ne_zero 2 (h_nozero x hx)
    have h_int_rhs :
        IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (continuousOn_id.pow 2).inv₀ ?_
      intro x hx
      exact pow_ne_zero 2 (h_nozero x hx)
    have h_point :
        ∀ x ∈ Set.Icc s t, |(-((x ^ 2)⁻¹) * (-Real.cos x))| ≤ (x ^ 2)⁻¹ := by
      intro x hx
      have hx_inv_nonneg : 0 ≤ (x ^ 2)⁻¹ := by positivity
      calc
        |(-((x ^ 2)⁻¹) * (-Real.cos x))| = |(x ^ 2)⁻¹| * |Real.cos x| := by
          simp [abs_mul]
        _ ≤ |(x ^ 2)⁻¹| * 1 := by gcongr; exact abs_cos_le_one x
        _ = (x ^ 2)⁻¹ := by simp [abs_of_nonneg hx_inv_nonneg]
    calc
      |∫ x in s..t, -((x ^ 2)⁻¹) * (-Real.cos x)|
          ≤ ∫ x in s..t, |(-((x ^ 2)⁻¹) * (-Real.cos x))| :=
        intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ ∫ x in s..t, (x ^ 2)⁻¹ :=
        intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hst h_int_abs h_int_rhs h_point
  have h_inv_le : t⁻¹ ≤ s⁻¹ := (inv_le_inv₀ ht_pos hs_pos).2 hst
  have h_inv_sq_bound : ∫ x in s..t, (x ^ 2)⁻¹ ≤ s⁻¹ := by
    calc
      ∫ x in s..t, (x ^ 2)⁻¹ = s⁻¹ - t⁻¹ := h_inv_sq_int
      _ ≤ s⁻¹ := by nlinarith [inv_nonneg.mpr ht_pos.le]
  calc
    |∫ x in s..t, Real.sinc x|
        = |t⁻¹ * (-Real.cos t) - s⁻¹ * (-Real.cos s)
            - ∫ x in s..t, -((x ^ 2)⁻¹) * (-Real.cos x)| := by
            rw [hsinc_eq, hparts]
    _ ≤ |t⁻¹ * (-Real.cos t) - s⁻¹ * (-Real.cos s)| +
          |∫ x in s..t, -((x ^ 2)⁻¹) * (-Real.cos x)| := by
            simpa using
              (abs_sub (t⁻¹ * (-Real.cos t) - s⁻¹ * (-Real.cos s))
                (∫ x in s..t, -((x ^ 2)⁻¹) * (-Real.cos x)))
    _ ≤ (|t⁻¹ * (-Real.cos t)| + |s⁻¹ * (-Real.cos s)|) + ∫ x in s..t, (x ^ 2)⁻¹ := by
      have hsub :
          |t⁻¹ * (-Real.cos t) - s⁻¹ * (-Real.cos s)| ≤
            |t⁻¹ * (-Real.cos t)| + |s⁻¹ * (-Real.cos s)| := by
          simpa using (abs_sub (t⁻¹ * (-Real.cos t)) (s⁻¹ * (-Real.cos s)))
      linarith [hsub, h_rem_int]
    _ ≤ (t⁻¹ + s⁻¹) + s⁻¹ := by
      linarith [h_term1, h_term2, h_inv_sq_bound]
    _ ≤ (3 : ℝ) * s⁻¹ := by nlinarith [h_inv_le]
    _ = 3 / s := by simp [div_eq_mul_inv]

/-- The primitive `t ↦ ∫_0^t Real.sinc` has a finite limit at `+∞`. -/
private lemma Real.exists_tendsto_integral_sinc :
    ∃ L : ℝ, Tendsto (fun t : ℝ => ∫ x in (0 : ℝ)..t, Real.sinc x) atTop (nhds L) := by
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, Real.sinc x
  have hInt : ∀ a b : ℝ, IntervalIntegrable Real.sinc MeasureTheory.volume a b := by
    intro a b
    simpa using (Real.continuous_sinc.intervalIntegrable a b)
  have hCauchy : Cauchy (Filter.map F atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨(Filter.map_neBot_iff F).2 atTop_neBot, ?_⟩
    intro ε hε
    let N : ℝ := max 1 (3 / ε)
    refine ⟨F '' Set.Ioi N, ?_, ?_⟩
    · change F ⁻¹' (F '' Set.Ioi N) ∈ atTop
      refine Filter.mem_of_superset (Ioi_mem_atTop N) ?_
      intro x hx
      exact ⟨x, hx, rfl⟩
    · intro u hu v hv
      rcases hu with ⟨x, hx, rfl⟩
      rcases hv with ⟨y, hy, rfl⟩
      have hmin_gt : N < min x y := lt_min hx hy
      have hmin_ge_one : (1 : ℝ) ≤ min x y := le_trans (le_max_left 1 (3 / ε)) hmin_gt.le
      have htail_xy : |∫ z in y..x, Real.sinc z| ≤ 3 / (min x y) := by
        by_cases hyx : y ≤ x
        · have hy_one : (1 : ℝ) ≤ y := le_trans (le_max_left 1 (3 / ε)) hy.le
          have htail : |∫ z in y..x, Real.sinc z| ≤ 3 / y := Real.abs_integral_sinc_le hy_one hyx
          simpa [min_eq_right hyx] using htail
        · have hxy : x ≤ y := le_of_lt (lt_of_not_ge hyx)
          have hx_one : (1 : ℝ) ≤ x := le_trans (le_max_left 1 (3 / ε)) hx.le
          have htail : |∫ z in x..y, Real.sinc z| ≤ 3 / x := Real.abs_integral_sinc_le hx_one hxy
          have hsymm : |∫ z in y..x, Real.sinc z| = |∫ z in x..y, Real.sinc z| := by
            rw [intervalIntegral.integral_symm, abs_neg]
          simpa [hsymm, min_eq_left hxy] using htail
      have hdist_le : dist (F x) (F y) ≤ 3 / (min x y) := by
        have hdiff :
            F x - F y = ∫ z in y..x, Real.sinc z := by
          simpa [F] using
            (intervalIntegral.integral_interval_sub_left
              (a := (0 : ℝ)) (b := x) (c := y) (hInt 0 x) (hInt 0 y))
        calc
          dist (F x) (F y) = |F x - F y| := by rw [Real.dist_eq]
          _ = |∫ z in y..x, Real.sinc z| := by rw [hdiff]
          _ ≤ 3 / (min x y) := htail_xy
      have hthree_over_eps_lt : 3 / ε < min x y :=
        lt_of_le_of_lt (le_max_right 1 (3 / ε)) hmin_gt
      have hmin_pos : 0 < min x y := lt_of_lt_of_le zero_lt_one hmin_ge_one
      have hbound : 3 / (min x y) < ε := by
        have hmul : 3 < min x y * ε := (div_lt_iff₀ hε).1 hthree_over_eps_lt
        exact (div_lt_iff₀ hmin_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
      exact lt_of_le_of_lt hdist_le hbound
  exact (cauchy_map_iff_exists_tendsto (l := atTop) (f := F)).1 hCauchy

/-- Integral representation `Real.sinc x = ∫_0^1 cos (t x) dt`. -/
lemma Real.sinc_eq_integral_cos_mul (x : ℝ) :
    Real.sinc x = ∫ t in (0 : ℝ)..1, Real.cos (t * x) := by
  by_cases hx : x = 0
  · subst hx
    simp [Real.sinc]
  · have hmul :
      ∫ t in (0 : ℝ)..1, Real.cos (t * x)
        = x⁻¹ * ∫ u in (0 : ℝ)..x, Real.cos u := by
      simpa [zero_mul, one_mul] using
        (intervalIntegral.integral_comp_mul_right (f := Real.cos) (a := (0 : ℝ)) (b := 1)
          (c := x) hx)
    calc
      Real.sinc x = Real.sin x / x := by simp [Real.sinc, hx]
      _ = x⁻¹ * ∫ u in (0 : ℝ)..x, Real.cos u := by
        rw [integral_cos, Real.sin_zero, sub_zero, div_eq_mul_inv, mul_comm]
      _ = ∫ t in (0 : ℝ)..1, Real.cos (t * x) := by
        rw [hmul]

/-- The measure on the positive real half-line with density `exp (-a * x)` with respect to Lebesgue measure. -/
private noncomputable def Real.exponentialWeight (a : ℝ) : MeasureTheory.Measure ℝ :=
  (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-a * x)))

/-- For `a > 0`, the characteristic function of the positive-half-line exponential density at `t` equals `1 / (a - t * I)`. -/
private lemma Real.charFun_exponentialWeight (a t : ℝ) (ha : 0 < a) :
    MeasureTheory.charFun (Real.exponentialWeight a) t = (1 : ℂ) / (a - t * Complex.I) := by
  rw [MeasureTheory.charFun_apply_real, Real.exponentialWeight]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have hrew :
      (fun x : ℝ => ((ENNReal.ofReal (Real.exp (-a * x))).toReal : ℝ) •
          Complex.exp ((t * x) * Complex.I))
        =ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
          (fun x : ℝ => Complex.exp (((-(a : ℂ)) + t * Complex.I) * x)) := by
      refine Filter.Eventually.of_forall ?_
      intro x
      have hcoef : ((ENNReal.ofReal (Real.exp (-a * x))).toReal : ℝ) = Real.exp (-a * x) :=
        ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
      calc
        ((ENNReal.ofReal (Real.exp (-a * x))).toReal : ℝ) • Complex.exp ((t * x) * Complex.I)
            = (Real.exp (-a * x)) • Complex.exp ((t * x) * Complex.I) := by rw [hcoef]
        _ = ((Real.exp (-a * x) : ℂ)) * Complex.exp ((t * x) * Complex.I) := by simp
        _ = (Complex.exp (((-(a : ℂ)) * x))) * Complex.exp ((t * x) * Complex.I) := by
              have harg : ((-(a : ℂ)) * x) = ((-(a * x) : ℝ) : ℂ) := by norm_num
              rw [harg]
              simpa using (Complex.ofReal_exp (-(a * x))).symm
        _ = Complex.exp (((-(a : ℂ)) * x) + ((t * x) * Complex.I)) := by rw [← Complex.exp_add]
        _ = Complex.exp (((-(a : ℂ)) + t * Complex.I) * x) := by
          congr 1
          ring
    have hIoi :
        ∫ x : ℝ in Set.Ioi (0 : ℝ), Complex.exp (((-(a : ℂ)) + t * Complex.I) * x)
          = -Complex.exp (((-(a : ℂ)) + t * Complex.I) * 0) / ((-(a : ℂ)) + t * Complex.I) := by
      simpa using integral_exp_mul_complex_Ioi (a := (-(a : ℂ) + t * Complex.I))
        (by
          simpa [Complex.add_re, Complex.neg_re, Complex.mul_re, ha] using
            (show -(a : ℝ) < 0 by linarith)) 0
    rw [MeasureTheory.integral_congr_ae hrew]
    calc
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Complex.exp (((-(a : ℂ)) + t * Complex.I) * x)
          = -Complex.exp (((-(a : ℂ)) + t * Complex.I) * 0) / ((-(a : ℂ)) + t * Complex.I) := hIoi
      _ = -(((-(a : ℂ)) + t * Complex.I)⁻¹) := by simp [div_eq_mul_inv, mul_comm]
      _ = (a - t * Complex.I)⁻¹ := by
        have hden : ((-(a : ℂ)) + t * Complex.I) = -(a - t * Complex.I) := by ring
        rw [hden, inv_neg, neg_neg]
      _ = (1 : ℂ) / (a - t * Complex.I) := by simp [one_div]
  · fun_prop
  · have hInt : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
    simpa [mul_comm, mul_left_comm, mul_assoc] using hInt.lintegral_lt_top

/-- For `a > 0`, the integral of `exp (-a * x) * sinc x` over the positive half-line equals `arctan (a⁻¹)`. -/
lemma Real.integral_exp_neg_mul_sinc (a : ℝ) (ha : 0 < a) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc x) = Real.arctan (a⁻¹) := by
  have hIntExp : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  have hlin :
      (∫⁻ x, ENNReal.ofReal (Real.exp (-a * x)) ∂ (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) < ⊤ := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hIntExp.lintegral_lt_top
  have hfinite : MeasureTheory.IsFiniteMeasure (Real.exponentialWeight a) := by
    refine ⟨?_⟩
    show (Real.exponentialWeight a) Set.univ < ⊤
    rw [Real.exponentialWeight, MeasureTheory.withDensity_apply _ MeasurableSet.univ]
    simpa using hlin
  have hchar :
      ∫ t in (-1 : ℝ)..1, MeasureTheory.charFun (Real.exponentialWeight a) t
        = 2 * (1 : ℂ) * ↑(∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := by
    simpa using (@MeasureTheory.integral_charFun_Icc (Real.exponentialWeight a) (1 : ℝ) hfinite (by positivity))
  have hcharEq :
      ∫ t in (-1 : ℝ)..1, (1 : ℂ) / (a - t * Complex.I)
        = 2 * (1 : ℂ) * ↑(∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := by
    calc
      ∫ t in (-1 : ℝ)..1, (1 : ℂ) / (a - t * Complex.I)
          = ∫ t in (-1 : ℝ)..1, MeasureTheory.charFun (Real.exponentialWeight a) t := by
              refine intervalIntegral.integral_congr ?_
              intro t ht
              simpa using (Real.charFun_exponentialWeight a t ha).symm
      _ = 2 * (1 : ℂ) * ↑(∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := hchar
  have hEqRe := congrArg Complex.re hcharEq
  have hLHS :
      Complex.re (∫ t in (-1 : ℝ)..1, (1 : ℂ) / (a - t * Complex.I))
        = 2 * Real.arctan (a⁻¹) := by
    have hden_ne : ∀ t : ℝ, (a - t * Complex.I : ℂ) ≠ 0 := by
      intro t h0
      have hRe : a = 0 := by
        simpa [Complex.sub_re, Complex.mul_re] using congrArg Complex.re h0
      exact ha.ne' hRe
    have hInt : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / (a - t * Complex.I)) MeasureTheory.volume (-1) 1 := by
      have hcont_den : Continuous (fun t : ℝ => (a - t * Complex.I : ℂ)) := by
        fun_prop
      have hcont_inv : Continuous (fun t : ℝ => (a - t * Complex.I : ℂ)⁻¹) :=
        hcont_den.inv₀ hden_ne
      have hcont : Continuous (fun t : ℝ => (1 : ℂ) / (a - t * Complex.I)) := by
        simpa [one_div] using hcont_inv
      exact hcont.intervalIntegrable (-1) 1
    have hReComm :
        (∫ t in (-1 : ℝ)..1, Complex.re ((1 : ℂ) / (a - t * Complex.I)))
          = Complex.re (∫ t in (-1 : ℝ)..1, (1 : ℂ) / (a - t * Complex.I)) := by
      simpa using (ContinuousLinearMap.intervalIntegral_comp_comm (μ := MeasureTheory.volume)
        (a := (-1 : ℝ)) (b := (1 : ℝ)) (L := Complex.reCLM)
        (f := fun t : ℝ => (1 : ℂ) / (a - t * Complex.I)) hInt)
    have hcore :
        (∫ t in (-1 : ℝ)..1, Complex.re ((1 : ℂ) / (a - t * Complex.I)))
          = 2 * Real.arctan (a⁻¹) := by
      have hform :
          (fun t : ℝ => Complex.re ((1 : ℂ) / (a - t * Complex.I)))
            = fun t : ℝ => a / (a ^ 2 + t ^ 2) := by
        funext t
        calc
          Complex.re ((1 : ℂ) / (a - t * Complex.I))
              = Complex.re ((a - t * Complex.I)⁻¹) := by simp [one_div]
          _ = (a - t * Complex.I).re / Complex.normSq (a - t * Complex.I) := by rw [Complex.inv_re]
          _ = a / (a ^ 2 + t ^ 2) := by simp [Complex.normSq, pow_two]
      rw [hform]
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hEqIntegrand :
          (fun t : ℝ => a / (a ^ 2 + t ^ 2)) =
            fun t : ℝ => a⁻¹ * (1 + (t / a) ^ 2)⁻¹ := by
        funext t
        field_simp [ha0]
      rw [hEqIntegrand]
      rw [intervalIntegral.integral_const_mul]
      have hsub :
          a⁻¹ * (∫ t in (-1 : ℝ)..1, (1 + (t / a) ^ 2)⁻¹)
            = ∫ u in (-1 : ℝ) / a..(1 : ℝ) / a, (1 + u ^ 2)⁻¹ := by
        exact (intervalIntegral.inv_mul_integral_comp_div
          (f := fun u : ℝ => (1 + u ^ 2)⁻¹) (a := (-1 : ℝ)) (b := (1 : ℝ)) (c := a))
      have hInt2 :
          (∫ u in (-1 : ℝ) / a..(1 : ℝ) / a, (1 + u ^ 2)⁻¹)
            = Real.arctan ((1 : ℝ) / a) - Real.arctan ((-1 : ℝ) / a) := by
        simpa using (integral_inv_one_add_sq (a := (-1 : ℝ) / a) (b := (1 : ℝ) / a))
      have hfinal :
          Real.arctan ((1 : ℝ) / a) - Real.arctan ((-1 : ℝ) / a) = 2 * Real.arctan (a⁻¹) := by
        have h1 : ((1 : ℝ) / a) = a⁻¹ := by simp [one_div]
        have h2 : ((-1 : ℝ) / a) = -a⁻¹ := by field_simp [ha0]
        rw [h1, h2, Real.arctan_neg]
        ring
      calc
        a⁻¹ * (∫ t in (-1 : ℝ)..1, (1 + (t / a) ^ 2)⁻¹)
            = ∫ u in (-1 : ℝ) / a..(1 : ℝ) / a, (1 + u ^ 2)⁻¹ := hsub
        _ = Real.arctan ((1 : ℝ) / a) - Real.arctan ((-1 : ℝ) / a) := hInt2
        _ = 2 * Real.arctan (a⁻¹) := hfinal
    calc
      Complex.re (∫ t in (-1 : ℝ)..1, (1 : ℂ) / (a - t * Complex.I))
        = (∫ t in (-1 : ℝ)..1, Complex.re ((1 : ℂ) / (a - t * Complex.I))) := by
            symm
            exact hReComm
      _ = 2 * Real.arctan (a⁻¹) := hcore
  have hRHS :
      Complex.re (2 * (1 : ℂ) * ↑(∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)))
        = 2 * (∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := by
    norm_num
  have hMuVal : (∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) = Real.arctan (a⁻¹) := by
    have : 2 * Real.arctan (a⁻¹) = 2 * (∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := by
      calc
        2 * Real.arctan (a⁻¹)
            = Complex.re (∫ t in (-1 : ℝ)..1, (1 : ℂ) / (a - t * Complex.I)) := by
                symm
                exact hLHS
        _ = Complex.re (2 * (1 : ℂ) * ↑(∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a))) := hEqRe
        _ = 2 * (∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := hRHS
    linarith
  have hMuRewrite :
      (∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a))
        = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc (1 * x) := by
    rw [Real.exponentialWeight, integral_withDensity_eq_integral_toReal_smul]
    · refine MeasureTheory.integral_congr_ae ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      change ((ENNReal.ofReal (Real.exp (-a * x))).toReal : ℝ) • Real.sinc (1 * x) =
        Real.exp (-a * x) * Real.sinc (1 * x)
      have hcoef : ((ENNReal.ofReal (Real.exp (-a * x))).toReal : ℝ) = Real.exp (-a * x) :=
        ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))
      rw [hcoef]
      simp [smul_eq_mul]
    · fun_prop
    · simpa using hlin
  calc
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc x
        = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) * Real.sinc (1 * x) := by simp
    _ = (∫ x, Real.sinc (1 * x) ∂ (Real.exponentialWeight a)) := by rw [hMuRewrite]
    _ = Real.arctan (a⁻¹) := hMuVal

/-- If `F 0 = 0`, the derivative of `F` is `sinc` everywhere, and `F` has a finite limit at `+∞`, its exponentially weighted average at dilation `n + 1` is `arctan (n + 1)`. -/
private lemma Real.weighted_sinc_primitive_eval
    (F : ℝ → ℝ) (hF0 : F 0 = 0)
    (hFderiv : ∀ x : ℝ, HasDerivAt F (Real.sinc x) x)
    {L : ℝ} (hL : Tendsto F atTop (nhds L)) (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
      = Real.arctan ((n : ℝ) + 1) := by
  let α : ℝ := (n : ℝ) + 1
  have hα : 0 < α := by
    dsimp [α]
    positivity
  have hα0 : α ≠ 0 := ne_of_gt hα
  have hFcont : Continuous F := by
    refine continuous_iff_continuousAt.2 ?_
    intro x
    exact (hFderiv x).continuousAt
  have hIntLeft : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * F (α * x)) (Set.Ioi 0) :=
    MeasureTheory.integrableOn_exp_mul_comp_of_tendsto F hFcont hL α hα.le
  have hExpInt : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := by
    simpa [mul_comm] using (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0)
  have hIntSincBase :
      MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * Real.sinc (α * x)) (Set.Ioi 0) := by
    refine hExpInt.mono' ?_ ?_
    · have hcont : Continuous (fun x : ℝ => Real.exp (-x) * Real.sinc (α * x)) := by
        refine (Real.continuous_exp.comp (continuous_id.neg)).mul ?_
        exact Real.continuous_sinc.comp (continuous_const.mul continuous_id)
      exact hcont.aestronglyMeasurable
    · refine MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume) measurableSet_Ioi ?_
      intro x hx
      have hexp_nonneg : 0 ≤ Real.exp (-x) := le_of_lt (Real.exp_pos _)
      have hmul : |Real.exp (-x) * Real.sinc (α * x)| ≤ Real.exp (-x) := by
        calc
          |Real.exp (-x) * Real.sinc (α * x)|
              = Real.exp (-x) * |Real.sinc (α * x)| := by
                  simp [abs_mul, abs_of_nonneg hexp_nonneg]
          _ ≤ Real.exp (-x) * 1 := by
                gcongr
                exact Real.abs_sinc_le_one (α * x)
          _ = Real.exp (-x) := by ring
      simpa [Real.norm_eq_abs] using hmul
  have hIntA :
      MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x))) (Set.Ioi 0) := by
    simpa [MeasureTheory.IntegrableOn, mul_assoc, mul_left_comm, mul_comm] using hIntSincBase.const_mul α
  have hIntDeriv :
      MeasureTheory.IntegrableOn
        (fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x) - F (α * x))) (Set.Ioi 0) := by
    have hSub :
        MeasureTheory.IntegrableOn
          (fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x)) - Real.exp (-x) * F (α * x))
          (Set.Ioi 0) :=
      hIntA.sub hIntLeft
    refine (MeasureTheory.integrableOn_congr_fun ?_ measurableSet_Ioi).2 hSub
    intro x hx
    ring
  have hScale : Tendsto (fun x : ℝ => α * x) atTop atTop := by
    have h : Tendsto (fun x : ℝ => x * α) atTop atTop :=
      Filter.Tendsto.atTop_mul_const hα tendsto_id
    simpa [mul_comm] using h
  have hFScale : Tendsto (fun x : ℝ => F (α * x)) atTop (nhds L) :=
    hL.comp hScale
  have hExp0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds (0 : ℝ)) := by
    change Tendsto (Real.exp ∘ Neg.neg) atTop (nhds (0 : ℝ))
    exact Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hLimG : Tendsto (fun x : ℝ => Real.exp (-x) * F (α * x)) atTop (nhds (0 : ℝ)) := by
    have h := hExp0.mul hFScale
    simpa using h
  have hDeriv :
      ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun y : ℝ => Real.exp (-y) * F (α * y))
          (Real.exp (-x) * (α * Real.sinc (α * x) - F (α * x))) x := by
    intro x hx
    have hExpDeriv : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [Function.comp_def, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hFScaleDeriv : HasDerivAt (fun y : ℝ => F (α * y)) (α * Real.sinc (α * x)) x := by
      simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
        (hFderiv (x * α)).comp x (hasDerivAt_mul_const (x := x) α)
    convert hExpDeriv.mul hFScaleDeriv using 1 <;> (first | rfl | ring)
  have hDerivIntEq :
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x) - F (α * x)) = 0 := by
    have hFTC := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun y : ℝ => Real.exp (-y) * F (α * y))
      (f' := fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x) - F (α * x)))
      (a := 0) (m := (0 : ℝ)) hDeriv hIntDeriv hLimG
    simpa [hF0] using hFTC
  have hSubEq :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x)))
        - (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (α * x)) = 0 := by
    have hSubInt :=
      MeasureTheory.integral_sub (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
        (f := fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x)))
        (g := fun x : ℝ => Real.exp (-x) * F (α * x)) hIntA hIntLeft
    have hEqDeriv :
        (fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x) - F (α * x))) =
          (fun x : ℝ => Real.exp (-x) * (α * Real.sinc (α * x)) - Real.exp (-x) * F (α * x)) := by
      funext x
      ring
    calc
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x)))
          - (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (α * x))
          = ∫ x in Set.Ioi (0 : ℝ),
              (Real.exp (-x) * (α * Real.sinc (α * x)) - Real.exp (-x) * F (α * x)) := by
                symm
                exact hSubInt
      _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x) - F (α * x)) := by
            refine MeasureTheory.integral_congr_ae ?_
            exact Filter.EventuallyEq.of_eq hEqDeriv.symm
      _ = 0 := hDerivIntEq
  have hEqAF :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (α * x))
        = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x)) := by
    linarith
  have hEqAConst :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x)))
        = α * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sinc (α * x)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (MeasureTheory.integral_const_mul (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
        (r := α) (f := fun x : ℝ => Real.exp (-x) * Real.sinc (α * x)))
  have hScaleSinc :
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sinc (α * x))
        = α⁻¹ * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u) := by
    have hComp := MeasureTheory.integral_comp_mul_left_Ioi
      (g := fun u : ℝ => Real.exp (-(α⁻¹) * u) * Real.sinc u) (a := 0) (b := α) hα
    have hEqLeft :
        (fun x : ℝ => (Real.exp (-(α⁻¹) * (α * x)) * Real.sinc (α * x)))
          = (fun x : ℝ => Real.exp (-x) * Real.sinc (α * x)) := by
      funext x
      have hm : α⁻¹ * (α * x) = x := by field_simp [hα0]
      simp [hm]
    calc
      (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sinc (α * x))
          = (∫ x in Set.Ioi (0 : ℝ),
              (fun u : ℝ => Real.exp (-(α⁻¹) * u) * Real.sinc u) (α * x)) := by
                refine MeasureTheory.integral_congr_ae ?_
                exact Filter.EventuallyEq.of_eq hEqLeft.symm
      _ = α⁻¹ • ∫ x in Set.Ioi (α * (0 : ℝ)),
            (fun u : ℝ => Real.exp (-(α⁻¹) * u) * Real.sinc u) x := hComp
      _ = α⁻¹ * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u) := by
            simp [smul_eq_mul]
  have hAlphaMul :
      α * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sinc (α * x))
        = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u) := by
    calc
      α * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sinc (α * x))
          = α * (α⁻¹ * (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u)) := by
              rw [hScaleSinc]
      _ = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u) := by
            field_simp [hα0]
  have hDamped :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u) = Real.arctan α := by
    simpa [hα0] using (Real.integral_exp_neg_mul_sinc (a := α⁻¹) (inv_pos.mpr hα))
  calc
    (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
        = (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (α * x)) := by simp [α]
    _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * (α * Real.sinc (α * x)) := hEqAF
    _ = α * (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * Real.sinc (α * x)) := hEqAConst
    _ = (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(α⁻¹) * u) * Real.sinc u) := hAlphaMul
    _ = Real.arctan α := hDamped
    _ = Real.arctan ((n : ℝ) + 1) := by simp [α]

/-- The improper integral of the Real.sinc function over the real
line converges and equals `π`, but the integral of its absolute value diverges,
so the convergence is not absolute. -/
theorem ImproperIntegral.sinc_conditional :
    ImproperIntegral.RealLine Real.sinc Real.pi ∧
      ¬ ∃ l : ℝ, ImproperIntegral.RealLine (fun x : ℝ => |Real.sinc x|) l := by
  refine ⟨?hconv, ?hnotAbs⟩
  · -- Classical Dirichlet-integral fact:
    -- `∫_{-∞}^{∞} Real.sinc = π`, decomposed via
    -- `F(t) := ∫_0^t Real.sinc`.
    have hsinc_eq_real : (Real.sinc : ℝ → ℝ) = Real.sinc := rfl
    let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, Real.sinc x
    have hInt : ∀ a b : ℝ, MeasureTheory.IntegrableOn Real.sinc (Set.Icc a b) := by
      intro a b
      by_cases hab : a ≤ b
      · have hIntab : IntervalIntegrable Real.sinc MeasureTheory.volume a b := by
          simpa [hsinc_eq_real] using Real.continuous_sinc.intervalIntegrable a b
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := MeasureTheory.volume) hab).1 hIntab
      · have hIcc : Set.Icc a b = (∅ : Set ℝ) := Icc_eq_empty hab
        simpa [hIcc] using (MeasureTheory.integrableOn_empty : MeasureTheory.IntegrableOn Real.sinc (∅ : Set ℝ))
    have hF_neg : ∀ t : ℝ, F (-t) = -F t := by
      intro t
      have hsymm :
          (∫ x in (0 : ℝ)..t, Real.sinc x) = ∫ x in (-t)..0, Real.sinc x := by
        simpa [hsinc_eq_real] using
          (intervalIntegral.integral_comp_neg (f := Real.sinc) (a := (0 : ℝ)) (b := t))
      calc
        F (-t) = ∫ x in (0 : ℝ)..(-t), Real.sinc x := rfl
        _ = -∫ x in (-t)..0, Real.sinc x := by rw [intervalIntegral.integral_symm]
        _ = -∫ x in (0 : ℝ)..t, Real.sinc x := by rw [← hsymm]
        _ = -F t := rfl
    have htop_base : Tendsto F atTop (nhds (Real.pi / 2)) := by
      have htop_exists : ∃ L : ℝ, Tendsto F atTop (nhds L) := by
        simpa [F] using Real.exists_tendsto_integral_sinc
      have htop_value :
          ∀ L : ℝ, Tendsto F atTop (nhds L) → L = Real.pi / 2 := by
        intro L hL
        -- Dirichlet integral value identification:
        -- `lim_{t→∞} ∫_0^t Real.sinc = π/2`.
        have hF0 : F 0 = 0 := by
          simp [F]
        have hFderiv : ∀ x : ℝ, HasDerivAt F (Real.sinc x) x := by
          intro x
          have hInt : IntervalIntegrable Real.sinc MeasureTheory.volume (0 : ℝ) x := by
            simpa using Real.continuous_sinc.intervalIntegrable (0 : ℝ) x
          simpa [F, hsinc_eq_real] using
            (intervalIntegral.integral_hasDerivAt_right (f := Real.sinc) hInt
              (Real.continuous_sinc.stronglyMeasurableAtFilter
                (μ := MeasureTheory.volume) (l := nhds x))
              (Real.continuous_sinc.continuousAt))
        have hFcont : Continuous F := by
          refine continuous_iff_continuousAt.2 ?_
          intro x
          exact (hFderiv x).continuousAt
        have hSeqL :
            Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
              atTop (nhds L) :=
          MeasureTheory.tendsto_integral_exp_mul_dilate F L hFcont hL
        have hSeqEq :
            ∀ n : ℕ,
              (∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
                = Real.arctan ((n : ℝ) + 1) := by
          intro n
          exact Real.weighted_sinc_primitive_eval F hF0 hFderiv hL n
        have hArctanL :
            Tendsto (fun n : ℕ => Real.arctan ((n : ℝ) + 1)) atTop (nhds L) := by
          have hEqFun :
              (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * F (((n : ℝ) + 1) * x))
                = (fun n : ℕ => Real.arctan ((n : ℝ) + 1)) := by
            funext n
            exact hSeqEq n
          exact hSeqL.congr' (Filter.EventuallyEq.of_eq hEqFun)
        have hShift : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
          exact Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
        have hArctanPi :
            Tendsto (fun n : ℕ => Real.arctan ((n : ℝ) + 1)) atTop (nhds (Real.pi / 2)) := by
          exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp hShift
        exact tendsto_nhds_unique hArctanL hArctanPi
      rcases htop_exists with ⟨L, hL⟩
      have hLval : L = Real.pi / 2 := htop_value L hL
      simpa [hLval] using hL
    have hbot_base : Tendsto F atBot (nhds (-(Real.pi / 2))) := by
      have hcomp : Tendsto (fun t : ℝ => F (-t)) atBot (nhds (Real.pi / 2)) :=
        htop_base.comp tendsto_neg_atBot_atTop
      have hneg : Tendsto (fun t : ℝ => -F t) atBot (nhds (Real.pi / 2)) := by
        have hEq : (fun t : ℝ => F (-t)) = fun t => -F t := by
          funext t
          simpa using hF_neg t
        exact hcomp.congr' (Filter.EventuallyEq.of_eq hEq)
      simpa using hneg.neg
    have hprod :
        Tendsto (fun p : ℝ × ℝ => ∫ x in p.1..p.2, Real.sinc x)
          (Filter.atBot ×ˢ Filter.atTop) (nhds (Real.pi : ℝ)) := by
      have htemp :=
        ImproperIntegral.tendsto_intervalIntegral_atBot_atTop_of_base (f := Real.sinc) hInt
          (hbot := by simpa [F] using hbot_base)
          (htop := by simpa [F] using htop_base)
      have hpi : (Real.pi / 2) - (-(Real.pi / 2)) = (Real.pi : ℝ) := by ring
      simpa [hpi] using htemp
    exact ⟨hInt, hprod⟩
  · intro hAbs
    rcases hAbs with ⟨l, hAbsInt, hAbsTendsto⟩
    have hsinc_eq_real : (Real.sinc : ℝ → ℝ) = Real.sinc := rfl
    have habs_periodic : Function.Periodic (fun x : ℝ => |Real.sin x|) Real.pi := by
      intro x
      simp [Real.sin_add_pi]
    have habs_int_pi : (∫ x in (0 : ℝ)..Real.pi, |Real.sin x|) = (2 : ℝ) := by
      have hEq : EqOn (fun x : ℝ => |Real.sin x|) Real.sin (Set.uIcc (0 : ℝ) Real.pi) := by
        intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) Real.pi := by
          simpa [Set.uIcc_of_le Real.pi_pos.le] using hx
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx'.1 hx'.2)
      calc
        ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = ∫ x in (0 : ℝ)..Real.pi, Real.sin x := by
          exact intervalIntegral.integral_congr hEq
        _ = Real.cos (0 : ℝ) - Real.cos Real.pi := by simpa using (integral_sin (a := (0 : ℝ)) (b := Real.pi))
        _ = (2 : ℝ) := by norm_num [Real.cos_zero, Real.cos_pi]
    have hblock_abs_sin : ∀ n : ℕ,
        (∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sin x|) = (2 : ℝ) := by
      intro n
      have hperiod :
          ∫ x in ((n : ℝ) * Real.pi)..((n : ℝ) * Real.pi + Real.pi), |Real.sin x|
            = ∫ x in (0 : ℝ)..((0 : ℝ) + Real.pi), |Real.sin x| := by
        simpa using habs_periodic.intervalIntegral_add_eq ((n : ℝ) * Real.pi) (0 : ℝ)
      have hright :
          ((n : ℝ) * Real.pi) + Real.pi = (((n : ℝ) + 1) * Real.pi) := by ring
      calc
        ∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sin x|
            = ∫ x in ((n : ℝ) * Real.pi)..((n : ℝ) * Real.pi + Real.pi), |Real.sin x| := by
              simp [hright]
        _ = ∫ x in (0 : ℝ)..((0 : ℝ) + Real.pi), |Real.sin x| := hperiod
        _ = (2 : ℝ) := by simpa [habs_int_pi]
    have hblock_lower_pos :
        ∀ n : ℕ, 1 ≤ n →
          (2 : ℝ) / (((n : ℝ) + 1) * Real.pi)
            ≤ ∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sinc x| := by
      intro n hn
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hMpos : 0 < (((n : ℝ) + 1) * Real.pi) := by
        positivity
      have hpoint :
          ∀ x ∈ Set.Icc ((n : ℝ) * Real.pi) (((n : ℝ) + 1) * Real.pi),
            |Real.sin x| / (((n : ℝ) + 1) * Real.pi) ≤ |Real.sinc x| := by
        intro x hx
        have hx_pos : 0 < x := by
          have hnp : (0 : ℝ) < (n : ℝ) * Real.pi := by
            have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
            positivity
          exact lt_of_lt_of_le hnp hx.1
        have hx_le : x ≤ (((n : ℝ) + 1) * Real.pi) := hx.2
        have hinv : ((((n : ℝ) + 1) * Real.pi) : ℝ)⁻¹ ≤ x⁻¹ := by
          exact (inv_le_inv₀ hMpos hx_pos).2 hx_le
        have hmul :
            |Real.sin x| * ((((n : ℝ) + 1) * Real.pi) : ℝ)⁻¹ ≤ |Real.sin x| * x⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (abs_nonneg (Real.sin x))
        have hsinc :
            |Real.sinc x| = |Real.sin x| * x⁻¹ := by
          have hxne : x ≠ 0 := ne_of_gt hx_pos
          simp [hsinc_eq_real, Real.sinc_of_ne_zero hxne, abs_of_pos hx_pos, div_eq_mul_inv]
        simpa [div_eq_mul_inv, hsinc] using hmul
      have hIntLeft :
          IntervalIntegrable (fun x : ℝ => |Real.sin x| / (((n : ℝ) + 1) * Real.pi))
            MeasureTheory.volume (((n : ℝ) * Real.pi)) ((((n : ℝ) + 1) * Real.pi)) := by
        refine Continuous.intervalIntegrable ?_ _ _
        continuity
      have hIntRight :
          IntervalIntegrable (fun x : ℝ => |Real.sinc x|) MeasureTheory.volume (((n : ℝ) * Real.pi))
            ((((n : ℝ) + 1) * Real.pi)) := by
        simpa [hsinc_eq_real] using (Real.continuous_sinc.abs.intervalIntegrable
          (((n : ℝ) * Real.pi)) ((((n : ℝ) + 1) * Real.pi)))
      have hmono :
          (∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi),
              |Real.sin x| / (((n : ℝ) + 1) * Real.pi))
            ≤ ∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sinc x| := by
        have hab : ((n : ℝ) * Real.pi) ≤ (((n : ℝ) + 1) * Real.pi) := by
          nlinarith [Real.pi_pos.le]
        exact intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab hIntLeft hIntRight
          (by intro x hx; exact hpoint x hx)
      have hconst :
          (∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi),
              |Real.sin x| / (((n : ℝ) + 1) * Real.pi))
            = (∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sin x|)
                / (((n : ℝ) + 1) * Real.pi) := by
        have hfun :
            (fun x : ℝ => |Real.sin x| / (((n : ℝ) + 1) * Real.pi))
              = (fun x : ℝ => |Real.sin x| * ((((n : ℝ) + 1) * Real.pi)⁻¹)) := by
          funext x
          simp [div_eq_mul_inv]
        rw [hfun, intervalIntegral.integral_mul_const]
        simp [div_eq_mul_inv]
      calc
        (2 : ℝ) / (((n : ℝ) + 1) * Real.pi)
            = (∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sin x|)
                / (((n : ℝ) + 1) * Real.pi) := by simp [hblock_abs_sin n]
        _ = (∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi),
              |Real.sin x| / (((n : ℝ) + 1) * Real.pi)) := by
              rw [hconst]
        _ ≤ ∫ x in ((n : ℝ) * Real.pi)..(((n : ℝ) + 1) * Real.pi), |Real.sinc x| := hmono
    have hpath :
        Tendsto (fun a : ℝ => (-a, a)) atTop (Filter.atBot ×ˢ Filter.atTop) :=
      tendsto_neg_atTop_atBot.prodMk tendsto_id
    have hsymm_to_l :
        Tendsto (fun a : ℝ => ∫ x in (-a)..a, |Real.sinc x|) atTop (nhds l) := by
      have hcomp := hAbsTendsto.comp hpath
      simpa only [Function.comp_def] using hcomp
    have hseq_to_l :
        Tendsto (fun n : ℕ => ∫ x in (-(((n : ℝ) + 1) * Real.pi))..(((n : ℝ) + 1) * Real.pi),
          |Real.sinc x|) atTop (nhds l) := by
      have hnat_toTop : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.pi) atTop atTop := by
        have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
          exact (Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).comp tendsto_natCast_atTop_atTop
        exact (Filter.tendsto_mul_const_atTop_of_pos Real.pi_pos).2 hnat
      exact hsymm_to_l.comp hnat_toTop
    have hharm :
        Tendsto (fun n : ℕ =>
            Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 1))) atTop atTop := by
      simpa using tendsto_sum_range_one_div_nat_succ_atTop
    have hseq_lower :
        ∀ n : ℕ,
          Finset.sum (Finset.range n)
            (fun i => (2 : ℝ) / (Real.pi + (Real.pi + Real.pi * (i : ℝ))))
            ≤ ∫ x in (-(((n : ℝ) + 1) * Real.pi))..(((n : ℝ) + 1) * Real.pi), |Real.sinc x| := by
      intro n
      let f : ℝ → ℝ := fun x => |Real.sinc x|
      let A : ℝ := ((n : ℝ) + 1) * Real.pi
      have hInt : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b := by
        intro a b
        exact intervalIntegral.intervalIntegrable_of_integrableOn_Icc_all (f := f) hAbsInt a b
      have hsplit :=
        (intervalIntegral.integral_add_adjacent_intervals (hInt (-A) Real.pi) (hInt Real.pi A)).symm
      have hleft_nonneg : 0 ≤ ∫ x in (-A)..Real.pi, f x := by
        have hA_nonneg : 0 ≤ A := by
          have hpi : 0 ≤ Real.pi := Real.pi_pos.le
          positivity
        have hle : -A ≤ Real.pi := by
          have hneg : -A ≤ (0 : ℝ) := by linarith
          exact le_trans hneg Real.pi_pos.le
        exact intervalIntegral.integral_nonneg hle (by
          intro x hx
          exact abs_nonneg (Real.sinc x))
      have htail_le : ∫ x in Real.pi..A, f x ≤ ∫ x in (-A)..A, f x := by
        linarith [hleft_nonneg, hsplit]
      let a : ℕ → ℝ := fun k => ((k : ℝ) + 1) * Real.pi
      have hsum_eq :
          Finset.sum (Finset.range n) (fun k => ∫ x in a k..a (k + 1), f x)
            = ∫ x in a 0..a n, f x := by
        exact intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume) (f := f)
          (by
            intro k hk
            exact hInt (a k) (a (k + 1)))
      have hsum_blocks :
          Finset.sum (Finset.range n)
            (fun k => ∫ x in (Real.pi + Real.pi * (k : ℝ))..(Real.pi + (Real.pi + Real.pi * (k : ℝ))), f x)
            = ∫ x in Real.pi..A, f x := by
        simpa [a, A, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm, mul_add,
          mul_assoc, mul_comm, mul_left_comm] using hsum_eq
      have hsum_le_blocks :
          Finset.sum (Finset.range n)
            (fun i => (2 : ℝ) / (Real.pi + (Real.pi + Real.pi * (i : ℝ))))
            ≤ Finset.sum (Finset.range n)
                (fun k => ∫ x in (Real.pi + Real.pi * (k : ℝ))..(Real.pi + (Real.pi + Real.pi * (k : ℝ))), f x) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
        simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm, mul_add,
          mul_assoc, mul_comm, mul_left_comm] using hblock_lower_pos (n := k + 1) hk1
      calc
        Finset.sum (Finset.range n)
          (fun i => (2 : ℝ) / (Real.pi + (Real.pi + Real.pi * (i : ℝ))))
            ≤ Finset.sum (Finset.range n)
                (fun k => ∫ x in (Real.pi + Real.pi * (k : ℝ))..(Real.pi + (Real.pi + Real.pi * (k : ℝ))), f x) :=
          hsum_le_blocks
        _ = ∫ x in Real.pi..A, f x := hsum_blocks
        _ ≤ ∫ x in (-A)..A, f x := htail_le
        _ = ∫ x in (-(((n : ℝ) + 1) * Real.pi))..(((n : ℝ) + 1) * Real.pi), |Real.sinc x| := by
          simp [f, A]
    have hseq_atTop :
        Tendsto (fun n : ℕ => ∫ x in (-(((n : ℝ) + 1) * Real.pi))..(((n : ℝ) + 1) * Real.pi),
          |Real.sinc x|) atTop atTop := by
      have hshift_harm :
          Tendsto (fun n : ℕ =>
              Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2))) atTop atTop := by
        have hplus :
            Tendsto (fun n : ℕ =>
                Finset.sum (Finset.range (n + 1)) (fun i => (1 : ℝ) / ((i : ℝ) + 1))) atTop atTop :=
          hharm.comp (tendsto_add_atTop_nat 1)
        have hEq :
            (fun n : ℕ =>
                Finset.sum (Finset.range (n + 1)) (fun i => (1 : ℝ) / ((i : ℝ) + 1)))
              = (fun n : ℕ =>
                  Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2)) + 1) := by
          funext n
          calc
            Finset.sum (Finset.range (n + 1)) (fun i => (1 : ℝ) / ((i : ℝ) + 1))
                = Finset.sum (Finset.range n)
                    (fun i => (1 : ℝ) / ((((i + 1 : ℕ) : ℝ) + 1))) + (1 : ℝ) := by
                    simpa using (Finset.sum_range_succ' (f := fun i => (1 : ℝ) / ((i : ℝ) + 1)) n)
            _ = Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2)) + 1 := by
                    congr 1
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    norm_num [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm]
        have hplus' :
            Tendsto
              (fun n : ℕ => Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2)) + 1)
              atTop atTop := by
          exact hplus.congr' (Filter.EventuallyEq.of_eq hEq)
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
          (tendsto_atTop_add_const_right atTop (-1 : ℝ) hplus')
      have hscaled :
          Tendsto (fun n : ℕ =>
              (2 / Real.pi) * (Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2)))
            ) atTop atTop := by
        have hpos : 0 < (2 / Real.pi : ℝ) := by positivity
        exact (Filter.tendsto_const_mul_atTop_of_pos hpos).2 hshift_harm
      have hterm :
          (fun n : ℕ =>
              Finset.sum (Finset.range n)
                (fun i => (2 : ℝ) / (Real.pi + (Real.pi + Real.pi * (i : ℝ)))))
            =
            (fun n : ℕ =>
              (2 / Real.pi) * (Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2)))) := by
        funext n
        calc
          Finset.sum (Finset.range n)
              (fun i => (2 : ℝ) / (Real.pi + (Real.pi + Real.pi * (i : ℝ))))
              = Finset.sum (Finset.range n)
                  (fun i => (2 / Real.pi) * ((1 : ℝ) / ((i : ℝ) + 2))) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                field_simp [Real.pi_ne_zero]
                ring
          _ = (2 / Real.pi) * (Finset.sum (Finset.range n) (fun i => (1 : ℝ) / ((i : ℝ) + 2))) := by
                simp [Finset.mul_sum]
      have hlower_tendsto :
          Tendsto (fun n : ℕ =>
              Finset.sum (Finset.range n)
                (fun i => (2 : ℝ) / (Real.pi + (Real.pi + Real.pi * (i : ℝ)))))
            atTop atTop := by
        exact hscaled.congr' (Filter.EventuallyEq.of_eq hterm.symm)
      exact Filter.tendsto_atTop_mono hseq_lower hlower_tendsto
    exact not_tendsto_nhds_of_tendsto_atTop hseq_atTop l hseq_to_l
