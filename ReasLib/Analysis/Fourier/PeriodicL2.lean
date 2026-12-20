/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# The `L²` inner product of periodic functions

For continuous one-periodic complex functions, integrating `f * conj g`
over `[0, 1]` defines a Hermitian inner product, linear in the first
argument. This module defines orthogonality, the associated `L²` norm
and distance, and convergence in that distance. It proves Cauchy–Schwarz
and Pythagoras and shows that the first exponential mode has norm one
and is orthogonal to the constant mode.

## References

* Terence Tao, *Analysis II*, Section 5.2.
-/

@[expose] public section

/-- The integral pairing of continuous one-periodic complex functions, linear in the first argument. -/
noncomputable def periodicInnerProduct
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℂ :=
  ∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)

/-- Orthogonality for continuous, `1`-periodic complex-valued functions. -/
def periodicOrthogonal
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : Prop :=
  periodicInnerProduct f g = 0

/-- The `L^2` metric on continuous, `1`-periodic complex-valued functions. -/
noncomputable def periodicL2Metric
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℝ :=
  Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x - g.1 x‖ ^ (2 : ℕ))

/-- A sequence of continuous one-periodic functions converges in L² when its L² distance to the limit tends to zero. -/
def periodicL2ConvergesTo
    (fSeq : ℕ → {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : Prop :=
  Filter.Tendsto (fun n => periodicL2Metric (fSeq n) f) Filter.atTop (nhds (0 : ℝ))

/-- The constant function `x ↦ 1` is continuous and `1`-periodic. -/
lemma continuous_periodic_constOne :
    Continuous (fun _ : ℝ => (1 : ℂ)) ∧ Function.Periodic (fun _ : ℝ => (1 : ℂ)) 1 := by
  constructor
  · simpa using (continuous_const : Continuous (fun _ : ℝ => (1 : ℂ)))
  · intro x
    simp

/-- The function `x ↦ exp(2πix)` is continuous and `1`-periodic. -/
lemma continuous_periodic_expTwoPiI :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) 1 := by
  constructor
  · have hPhase : Continuous (fun x : ℝ => (2 * Real.pi * Complex.I) * (x : ℂ)) :=
      continuous_const.mul Complex.continuous_ofReal
    simpa [mul_assoc] using! Complex.continuous_exp.comp hPhase
  · intro x
    calc
      Complex.exp (2 * Real.pi * Complex.I * (x + 1 : ℝ))
          = Complex.exp ((2 * Real.pi * Complex.I * (x : ℂ)) + (2 * Real.pi * Complex.I)) := by
              simp [mul_add, mul_assoc, add_comm, add_left_comm, add_assoc]
      _ = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * Complex.exp (2 * Real.pi * Complex.I) := by
            simpa using Complex.exp_add (2 * Real.pi * Complex.I * (x : ℂ)) (2 * Real.pi * Complex.I)
      _ = Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) := by
            simp [Complex.exp_two_pi_mul_I]
      _ = Complex.exp (2 * Real.pi * Complex.I * x) := by simp

/-- The `1`-periodic function induced by the constant function `x ↦ 1`. -/
noncomputable def constOnePeriodicFunction :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨fun _ : ℝ => (1 : ℂ), continuous_periodic_constOne⟩

/-- The `1`-periodic function induced by `x ↦ exp(2πix)`. -/
noncomputable def expTwoPiIPeriodicFunction :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x), continuous_periodic_expTwoPiI⟩

/-- The conjugate of the first Fourier exponential is the exponential with negative coefficient. -/
private lemma PeriodicL2.exp_integrand_rewrite (x : ℝ) :
    (1 : ℂ) * star (Complex.exp (2 * Real.pi * Complex.I * x)) =
      Complex.exp ((-(2 * Real.pi * Complex.I)) * x) := by
  set z : ℂ := 2 * Real.pi * Complex.I * x
  have hExp : star (Complex.exp z) = Complex.exp (star z) := by
    simpa using (Complex.exp_conj z).symm
  calc
    (1 : ℂ) * star (Complex.exp (2 * Real.pi * Complex.I * x))
        = (1 : ℂ) * star (Complex.exp z) := by simp [z]
    _ = star (Complex.exp z) := by simp
    _ = Complex.exp (star z) := hExp
    _ = Complex.exp ((-(2 * Real.pi * Complex.I)) * x) := by
          simp [z, mul_comm, mul_left_comm]

/-- The complex number −2πi is nonzero. -/
private lemma PeriodicL2.neg_two_pi_I_ne_zero :
    ((-(2 * Real.pi * Complex.I)) : ℂ) ≠ 0 := by
  exact neg_ne_zero.mpr Complex.two_pi_I_ne_zero

/-- The complex exponential of −2πi equals one. -/
private lemma PeriodicL2.exp_neg_two_pi_I_eq_one :
    Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
  simpa [Int.cast_neg, Int.cast_one, one_mul] using Complex.exp_int_mul_two_pi_mul_I (-1)

/-- The integral of the negative first Fourier exponential over the unit interval vanishes. -/
private lemma PeriodicL2.integral_exp_neg_two_pi_I_eq_zero :
    ∫ x in Set.Icc (0 : ℝ) 1, Complex.exp ((-(2 * Real.pi * Complex.I)) * x) = 0 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le
    (f := fun x : ℝ => Complex.exp ((-(2 * Real.pi * Complex.I)) * x)) h01]
  rw [integral_exp_mul_complex (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := (-(2 * Real.pi * Complex.I))) PeriodicL2.neg_two_pi_I_ne_zero]
  simp [PeriodicL2.exp_neg_two_pi_I_eq_one]

/-- The constant function one is orthogonal to the first complex Fourier mode. -/
theorem periodicInnerProduct_constOne_expTwoPiI :
    periodicInnerProduct constOnePeriodicFunction expTwoPiIPeriodicFunction = 0 := by
  simp [periodicInnerProduct, constOnePeriodicFunction, expTwoPiIPeriodicFunction]
  have hInt :
      (∫ x in Set.Icc (0 : ℝ) 1, (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * x))) =
        ∫ x in Set.Icc (0 : ℝ) 1, Complex.exp ((-(2 * Real.pi * Complex.I)) * x) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simpa using (PeriodicL2.exp_integrand_rewrite x)
  rw [hInt]
  exact PeriodicL2.integral_exp_neg_two_pi_I_eq_zero

/-- The `L^2` norm on continuous, `1`-periodic complex-valued functions induced by
the inner product `⟪f, g⟫ = ∫_[0,1] f \overline{g}`. -/
noncomputable def periodicL2Norm
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℝ :=
  Real.sqrt (periodicInnerProduct f f).re

/-- The first Fourier exponential times its complex conjugate equals one pointwise. -/
private lemma PeriodicL2.exp_mul_conj_exp_eq_one (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * x) *
        star (Complex.exp (2 * Real.pi * Complex.I * x)) = (1 : ℂ) := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)
  have hzNorm : ‖z‖ = 1 := by
    dsimp [z]
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x))
  calc
    Complex.exp (2 * Real.pi * Complex.I * x) * star (Complex.exp (2 * Real.pi * Complex.I * x))
        = ((Complex.normSq z : ℝ) : ℂ) := by
            simpa [z] using (Complex.mul_conj z)
    _ = ((‖z‖ ^ (2 : ℕ) : ℝ) : ℂ) := by
          simp [Complex.normSq_eq_norm_sq]
    _ = (1 : ℂ) := by simp [hzNorm]

/-- The self-pairing of the first complex Fourier mode equals one. -/
lemma periodicInnerProduct_expTwoPiI_self :
    periodicInnerProduct expTwoPiIPeriodicFunction expTwoPiIPeriodicFunction = (1 : ℂ) := by
  unfold periodicInnerProduct
  have hInt :
      (∫ x in Set.Icc (0 : ℝ) 1,
          expTwoPiIPeriodicFunction.1 x * star (expTwoPiIPeriodicFunction.1 x))
        = ∫ x in Set.Icc (0 : ℝ) 1, (1 : ℂ) := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    simpa [expTwoPiIPeriodicFunction] using
      (PeriodicL2.exp_mul_conj_exp_eq_one x)
  rw [hInt]
  simp

/-- The real part of the self-pairing of the first Fourier mode equals one. -/
private lemma PeriodicL2.exp_self_inner_re_eq_one :
    (periodicInnerProduct expTwoPiIPeriodicFunction expTwoPiIPeriodicFunction).re = 1 := by
  rw [periodicInnerProduct_expTwoPiI_self]
  norm_num

/-- The first complex Fourier mode has L² norm one. -/
theorem expTwoPiIPeriodicFunction_l2Norm_eq_one :
    periodicL2Norm expTwoPiIPeriodicFunction = 1 := by
  simp [periodicL2Norm, PeriodicL2.exp_self_inner_re_eq_one]

/-- The self-pairing equals the integral of the complex cast of the pointwise squared norm. -/
lemma periodicInnerProduct_self_eq_setIntegral_normSq
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct f f =
      ∫ x in Set.Icc (0 : ℝ) 1, ((Complex.normSq (f.1 x) : ℝ) : ℂ) := by
  unfold periodicInnerProduct
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  simpa using (Complex.mul_conj (f.1 x))

/-- The real part of the self-pairing equals the interval integral of the pointwise squared norm. -/
lemma periodicInnerProduct_re_eq_intervalIntegral_normSq
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).re = ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x) := by
  have hInt :
      MeasureTheory.Integrable
        (fun x : ℝ => ((Complex.normSq (f.1 x) : ℝ) : ℂ))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact (Complex.continuous_ofReal.comp (Complex.continuous_normSq.comp f.2.1)).integrableOn_Icc
  have hSet :
      (periodicInnerProduct f f).re =
        ∫ x in Set.Icc (0 : ℝ) 1, Complex.normSq (f.1 x) := by
    rw [periodicInnerProduct_self_eq_setIntegral_normSq]
    have hReInt :
        (∫ x in Set.Icc (0 : ℝ) 1, Complex.normSq (f.1 x)) =
          (∫ x in Set.Icc (0 : ℝ) 1, ((Complex.normSq (f.1 x) : ℝ) : ℂ)).re := by
      simpa using (integral_re hInt)
    exact hReInt.symm
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rw [hSet, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (f := fun x : ℝ => Complex.normSq (f.1 x)) h01]

/-- A nonzero one-periodic function has a nonzero value in the closed unit interval. -/
lemma periodicFunction_exists_nonzero_in_unit_interval
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0 := by
  rcases not_forall.mp (by
      intro hAll
      apply hne
      ext x
      exact hAll x) with ⟨x0, hx0⟩
  let y : ℝ := x0 - (Int.floor x0 : ℤ) • (1 : ℝ)
  have hz : ((Int.floor x0 : ℤ) • (1 : ℝ)) = (Int.floor x0 : ℝ) := by simp
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [y]
      rw [hz]
      have hfloor : (Int.floor x0 : ℝ) ≤ x0 := Int.floor_le x0
      linarith
    · dsimp [y]
      rw [hz]
      have hlt : x0 < (Int.floor x0 : ℝ) + 1 := Int.lt_floor_add_one x0
      linarith
  have hy_eq : f.1 y = f.1 x0 := by
    dsimp [y]
    simpa using (f.2.2.sub_zsmul_eq (x := x0) (n := Int.floor x0))
  refine ⟨y, hy_mem, ?_⟩
  rw [hy_eq]
  exact hx0

/-- The real part of the self-pairing of a nonzero continuous one-periodic function is positive. -/
lemma periodicInnerProduct_re_pos_of_nonzero
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    0 < (periodicInnerProduct f f).re := by
  rcases periodicFunction_exists_nonzero_in_unit_interval f hne with ⟨x0, hx0mem, hx0ne⟩
  have hcontOn :
      ContinuousOn (fun x : ℝ => Complex.normSq (f.1 x)) (Set.Icc (0 : ℝ) 1) :=
    (Complex.continuous_normSq.comp f.2.1).continuousOn
  have hIntPos : 0 < ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x) := by
    refine intervalIntegral.integral_pos (a := (0 : ℝ)) (b := (1 : ℝ)) ?_ hcontOn ?_ ?_
    · norm_num
    · intro x hx
      exact Complex.normSq_nonneg (f.1 x)
    · refine ⟨x0, hx0mem, ?_⟩
      exact Complex.normSq_pos.mpr hx0ne
  rw [periodicInnerProduct_re_eq_intervalIntegral_normSq]
  exact hIntPos

/-- The real part of the self-pairing vanishes exactly for the zero function. -/
lemma periodicInnerProduct_re_eq_zero_iff
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).re = 0 ↔ f.1 = 0 := by
  constructor
  · intro hReZero
    by_contra hne
    have hPos : 0 < (periodicInnerProduct f f).re :=
      periodicInnerProduct_re_pos_of_nonzero f hne
    linarith
  · intro hfZero
    simpa [periodicInnerProduct, hfZero]

/-- The L² norm vanishes exactly when the real part of the self-pairing vanishes. -/
private lemma PeriodicL2.norm_eq_zero_iff_re_self_eq_zero
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm f = 0 ↔ (periodicInnerProduct f f).re = 0 := by
  have hNonneg : 0 ≤ (periodicInnerProduct f f).re := by
    have h01 : (0 : ℝ) ≤ 1 := by norm_num
    rw [periodicInnerProduct_re_eq_intervalIntegral_normSq]
    exact intervalIntegral.integral_nonneg h01 (fun x hx => Complex.normSq_nonneg (f.1 x))
  simpa [periodicL2Norm] using (Real.sqrt_eq_zero hNonneg)

/-- A continuous one-periodic function has L² norm zero exactly when it is the zero function. -/
lemma periodicL2Norm_eq_zero_iff
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm f = 0 ↔ f.1 = 0 := by
  exact (PeriodicL2.norm_eq_zero_iff_re_self_eq_zero f).trans
    (periodicInnerProduct_re_eq_zero_iff f)

/-- A continuous one-periodic complex function belongs to L² on the closed unit interval. -/
private lemma PeriodicL2.memLp_two_restrict_unit_interval
    (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    MeasureTheory.MemLp (fun x => u.1 x) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hInt :
      MeasureTheory.Integrable
        (fun x : ℝ => ‖u.1 x‖ ^ (2 : ℕ))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact (u.2.1.norm.pow 2).integrableOn_Icc
  exact
    (MeasureTheory.memLp_two_iff_integrable_sq_norm
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      (hf := u.2.1.aestronglyMeasurable)).2 hInt

/-- The norm of a value times a conjugated value equals the product of their norms. -/
private lemma PeriodicL2.norm_integrand_eq_mul_norm
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    ‖f.1 x * star (g.1 x)‖ = ‖f.1 x‖ * ‖g.1 x‖ := by
  simpa [norm_star] using norm_mul (f.1 x) (star (g.1 x))

/-- The integral of the product of two pointwise norms is bounded by their integral L² factors. -/
private lemma PeriodicL2.integral_mul_norm_le_l2_factors
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    ∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ * ‖g.1 x‖
      ≤ (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          * (∫ x in Set.Icc (0 : ℝ) 1, ‖g.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hfMem : MeasureTheory.MemLp (fun x => f.1 x) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa [μ] using PeriodicL2.memLp_two_restrict_unit_interval f
  have hgMem : MeasureTheory.MemLp (fun x => g.1 x) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa [μ] using PeriodicL2.memLp_two_restrict_unit_interval g
  simpa [μ] using
    (MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (f := fun x => f.1 x) (g := fun x => g.1 x)
      (p := (2 : ℝ)) (q := (2 : ℝ)) hpq hfMem hgMem)

/-- The integral L² factor on the closed unit interval equals the periodic L² norm. -/
private lemma PeriodicL2.integral_rpow_factor_eq_norm
    (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖u.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = periodicL2Norm u := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hReEq :
      (periodicInnerProduct u u).re =
        ∫ x in Set.Icc (0 : ℝ) 1, ‖u.1 x‖ ^ (2 : ℝ) := by
    calc
      (periodicInnerProduct u u).re
          = ∫ x in (0 : ℝ)..1, Complex.normSq (u.1 x) :=
            periodicInnerProduct_re_eq_intervalIntegral_normSq u
      _ = ∫ x in Set.Icc (0 : ℝ) 1, Complex.normSq (u.1 x) := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
            rw [← intervalIntegral.integral_of_le (f := fun x : ℝ => Complex.normSq (u.1 x)) h01]
      _ = ∫ x in Set.Icc (0 : ℝ) 1, ‖u.1 x‖ ^ (2 : ℝ) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            simp [Complex.normSq_eq_norm_sq, Real.rpow_natCast]
  rw [periodicL2Norm, ← hReEq]
  rw [Real.sqrt_eq_rpow]

/-- The absolute value of the integral pairing is at most the product of the L² norms. -/
lemma periodicInnerProduct_abs_le_periodicL2Norm_mul
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    ‖periodicInnerProduct f g‖ ≤ periodicL2Norm f * periodicL2Norm g := by
  have hNormIntegral :
      ‖periodicInnerProduct f g‖ ≤
        ∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x * star (g.1 x)‖ := by
    unfold periodicInnerProduct
    simpa using
      (MeasureTheory.norm_integral_le_integral_norm
        (f := fun x : ℝ => f.1 x * star (g.1 x))
        (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
  have hPointwiseNormRewrite :
      (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x * star (g.1 x)‖)
        = ∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ * ‖g.1 x‖ := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    exact PeriodicL2.norm_integrand_eq_mul_norm f g x
  have hHolder :
      ∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ * ‖g.1 x‖
        ≤ (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
            * (∫ x in Set.Icc (0 : ℝ) 1, ‖g.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
    PeriodicL2.integral_mul_norm_le_l2_factors f g
  have hfFactor :
      (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = periodicL2Norm f :=
    PeriodicL2.integral_rpow_factor_eq_norm f
  have hgFactor :
      (∫ x in Set.Icc (0 : ℝ) 1, ‖g.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = periodicL2Norm g :=
    PeriodicL2.integral_rpow_factor_eq_norm g
  refine hNormIntegral.trans ?_
  rw [hPointwiseNormRewrite]
  calc
    ∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ * ‖g.1 x‖
        ≤ (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
            * (∫ x in Set.Icc (0 : ℝ) 1, ‖g.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hHolder
    _ = periodicL2Norm f * periodicL2Norm g := by rw [hfFactor, hgFactor]

/-- Swapping the two values in the pairing integrand gives its complex conjugate. -/
private lemma PeriodicL2.swap_integrand_eq_conj
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    g.1 x * star (f.1 x) = star (f.1 x * star (g.1 x)) := by
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- Complex conjugation commutes with integration of the pairing integrand on the unit interval. -/
private lemma PeriodicL2.integral_conj_integrand
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (∫ x in Set.Icc (0 : ℝ) 1, star (f.1 x * star (g.1 x))) =
      star (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) := by
  simpa using
    (integral_conj
      (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))
      (f := fun x : ℝ => f.1 x * star (g.1 x)))

/-- Swapping the arguments of the integral pairing conjugates its value. -/
lemma periodicInnerProduct_hermitian
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct g f = star (periodicInnerProduct f g) := by
  unfold periodicInnerProduct
  calc
    ∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (f.1 x)
      = ∫ x in Set.Icc (0 : ℝ) 1, star (f.1 x * star (g.1 x)) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with x
          exact PeriodicL2.swap_integrand_eq_conj f g x
    _ = star (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) :=
          PeriodicL2.integral_conj_integrand f g
    _ = star (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) := rfl

/-- A nonzero value in the closed unit interval forces the real part of the self-pairing to be positive. -/
private lemma PeriodicL2.re_self_pos_of_exists_nonzero
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hExists : ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0) :
    0 < (periodicInnerProduct f f).re := by
  rcases hExists with ⟨x0, hx0mem, hx0ne⟩
  have hcontOn : ContinuousOn (fun x : ℝ => Complex.normSq (f.1 x)) (Set.Icc (0 : ℝ) 1) :=
    (Complex.continuous_normSq.comp f.2.1).continuousOn
  have hIntPos : 0 < ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x) := by
    refine intervalIntegral.integral_pos (a := (0 : ℝ)) (b := (1 : ℝ)) ?_ hcontOn ?_ ?_
    · norm_num
    · intro x hx
      exact Complex.normSq_nonneg (f.1 x)
    · refine ⟨x0, hx0mem, ?_⟩
      exact Complex.normSq_pos.mpr hx0ne
  rw [periodicInnerProduct_re_eq_intervalIntegral_normSq]
  exact hIntPos

/-- The imaginary part of the self-pairing vanishes. -/
private lemma PeriodicL2.self_inner_im_eq_zero
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).im = 0 := by
  have hSelfConj : star (periodicInnerProduct f f) = periodicInnerProduct f f := by
    simpa using (periodicInnerProduct_hermitian f f).symm
  exact (Complex.conj_eq_iff_im.mp hSelfConj)

/-- The self-pairing is real and nonnegative, and vanishes exactly for the zero function. -/
lemma periodicInnerProduct_positivity
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (0 : ℝ) ≤ (periodicInnerProduct f f).re ∧
      (periodicInnerProduct f f).im = 0 ∧
      (periodicInnerProduct f f = 0 ↔ f.1 = 0) := by
  constructor
  · have h01 : (0 : ℝ) ≤ 1 := by norm_num
    rw [periodicInnerProduct_re_eq_intervalIntegral_normSq]
    exact intervalIntegral.integral_nonneg h01 (fun x hx => Complex.normSq_nonneg (f.1 x))
  constructor
  · exact PeriodicL2.self_inner_im_eq_zero f
  · constructor
    · intro hInnerZero
      by_contra hne
      have hExists : ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0 :=
        periodicFunction_exists_nonzero_in_unit_interval f hne
      have hPos : 0 < (periodicInnerProduct f f).re :=
        PeriodicL2.re_self_pos_of_exists_nonzero f hExists
      have hReZero : (periodicInnerProduct f f).re = 0 := by simpa [hInnerZero]
      linarith
    · intro hfZero
      simp [periodicInnerProduct, hfZero]

/-- The sum of two continuous, `1`-periodic complex-valued functions is continuous and
`1`-periodic. -/
lemma continuous_periodic_add
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    Continuous (f.1 + g.1) ∧ Function.Periodic (f.1 + g.1) 1 := by
  constructor
  · exact f.2.1.add g.2.1
  · simpa using f.2.2.add g.2.2

/-- A scalar multiple of a continuous, `1`-periodic complex-valued function is continuous
and `1`-periodic. -/
lemma continuous_periodic_smul
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    Continuous (c • f.1) ∧ Function.Periodic (c • f.1) 1 := by
  constructor
  · simpa [Pi.smul_apply] using! (continuous_const.mul f.2.1)
  · simpa [Pi.smul_apply] using! f.2.2.smul c

/-- The pointwise sum in `C(ℝ/ℤ; ℂ)` modeled as continuous, `1`-periodic functions
`ℝ → ℂ`. -/
noncomputable def addPeriodicFunction
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨f.1 + g.1, continuous_periodic_add f g⟩

/-- Scalar multiplication in `C(ℝ/ℤ; ℂ)` modeled as continuous, `1`-periodic functions
`ℝ → ℂ`. -/
noncomputable def smulPeriodicFunction
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨c • f.1, continuous_periodic_smul c f⟩

/-- The self-pairing integrand of a pointwise sum expands into its four product terms. -/
private lemma PeriodicL2.add_self_integrand_expand
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    ((f.1 + g.1) x) * star ((f.1 + g.1) x) =
      f.1 x * star (f.1 x) + f.1 x * star (g.1 x) + g.1 x * star (f.1 x) +
        g.1 x * star (g.1 x) := by
  simp [add_mul, mul_add, add_assoc, add_left_comm, add_comm]

/-- The self-pairing of a pointwise sum is the sum of the two diagonal and two cross pairings. -/
lemma periodicInnerProduct_add_self
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g) =
      periodicInnerProduct f f + periodicInnerProduct f g +
        periodicInnerProduct g f + periodicInnerProduct g g := by
  have hIntFF :
      MeasureTheory.Integrable
        (fun x : ℝ => f.1 x * star (f.1 x))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact (f.2.1.mul (continuous_star.comp f.2.1)).integrableOn_Icc
  have hIntFG :
      MeasureTheory.Integrable
        (fun x : ℝ => f.1 x * star (g.1 x))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact (f.2.1.mul (continuous_star.comp g.2.1)).integrableOn_Icc
  have hIntGF :
      MeasureTheory.Integrable
        (fun x : ℝ => g.1 x * star (f.1 x))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact (g.2.1.mul (continuous_star.comp f.2.1)).integrableOn_Icc
  have hIntGG :
      MeasureTheory.Integrable
        (fun x : ℝ => g.1 x * star (g.1 x))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    exact (g.2.1.mul (continuous_star.comp g.2.1)).integrableOn_Icc
  have hIntLeft :
      MeasureTheory.Integrable
        (fun x : ℝ => f.1 x * star (f.1 x) + f.1 x * star (g.1 x))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hIntFF.add hIntFG
  have hIntRight :
      MeasureTheory.Integrable
        (fun x : ℝ => g.1 x * star (f.1 x) + g.1 x * star (g.1 x))
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hIntGF.add hIntGG
  unfold periodicInnerProduct
  calc
    ∫ x in Set.Icc (0 : ℝ) 1,
        (addPeriodicFunction f g).1 x * star ((addPeriodicFunction f g).1 x)
        = ∫ x in Set.Icc (0 : ℝ) 1,
            (f.1 x * star (f.1 x) + f.1 x * star (g.1 x)) +
              (g.1 x * star (f.1 x) + g.1 x * star (g.1 x)) := by
            refine MeasureTheory.integral_congr_ae ?_
            filter_upwards with x
            have hPointwise :
                ((addPeriodicFunction f g).1 x) * star ((addPeriodicFunction f g).1 x) =
                  f.1 x * star (f.1 x) + f.1 x * star (g.1 x) + g.1 x * star (f.1 x) +
                    g.1 x * star (g.1 x) := by
              simpa [addPeriodicFunction] using
                (PeriodicL2.add_self_integrand_expand f g x)
            calc
              ((addPeriodicFunction f g).1 x) * star ((addPeriodicFunction f g).1 x)
                  = f.1 x * star (f.1 x) + f.1 x * star (g.1 x) + g.1 x * star (f.1 x) +
                      g.1 x * star (g.1 x) := hPointwise
              _ = (f.1 x * star (f.1 x) + f.1 x * star (g.1 x)) +
                    (g.1 x * star (f.1 x) + g.1 x * star (g.1 x)) := by
                    ring
    _ = (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (f.1 x) + f.1 x * star (g.1 x)) +
          (∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (f.1 x) + g.1 x * star (g.1 x)) := by
            rw [MeasureTheory.integral_add hIntLeft hIntRight]
    _ = (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (f.1 x)) +
          (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) +
          ((∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (f.1 x)) +
            (∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (g.1 x))) := by
            rw [MeasureTheory.integral_add hIntFF hIntFG,
              MeasureTheory.integral_add hIntGF hIntGG]
    _ = (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (f.1 x)) +
          (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) +
          (∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (f.1 x)) +
          (∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (g.1 x)) := by
            ring

/-- The real part of the self-pairing equals the square of the L² norm. -/
lemma periodicInnerProduct_re_self_eq_sq_l2Norm
    (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct u u).re = periodicL2Norm u ^ (2 : ℕ) := by
  have hNonneg : 0 ≤ (periodicInnerProduct u u).re :=
    (periodicInnerProduct_positivity u).1
  have hSq : (Real.sqrt (periodicInnerProduct u u).re) ^ (2 : ℕ) =
      (periodicInnerProduct u u).re := by
    simpa [pow_two] using (Real.sq_sqrt hNonneg)
  simpa [periodicL2Norm] using hSq.symm

/-- The sum of the real parts of the cross pairings is bounded by twice the product of the L² norms. -/
private lemma PeriodicL2.cross_re_sum_le_two_mul_norm
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f g).re + (periodicInnerProduct g f).re ≤
      2 * (periodicL2Norm f * periodicL2Norm g) := by
  have hReLeNorm : (periodicInnerProduct f g).re ≤ ‖periodicInnerProduct f g‖ :=
    Complex.re_le_norm (periodicInnerProduct f g)
  have hNormLe : ‖periodicInnerProduct f g‖ ≤ periodicL2Norm f * periodicL2Norm g :=
    periodicInnerProduct_abs_le_periodicL2Norm_mul f g
  have hReLe : (periodicInnerProduct f g).re ≤ periodicL2Norm f * periodicL2Norm g :=
    hReLeNorm.trans hNormLe
  have hSwapRe : (periodicInnerProduct g f).re = (periodicInnerProduct f g).re := by
    calc
      (periodicInnerProduct g f).re = (star (periodicInnerProduct f g)).re := by
        rw [periodicInnerProduct_hermitian]
      _ = (periodicInnerProduct f g).re := by simp
  calc
    (periodicInnerProduct f g).re + (periodicInnerProduct g f).re
        = 2 * (periodicInnerProduct f g).re := by
            rw [hSwapRe]
            ring
    _ ≤ 2 * (periodicL2Norm f * periodicL2Norm g) := by
          gcongr

/-- The real self-pairing of a sum is bounded by the square of the sum of the L² norms. -/
private lemma PeriodicL2.re_add_self_le_sq_sum_norm
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re ≤
      (periodicL2Norm f + periodicL2Norm g) ^ (2 : ℕ) := by
  have hExpandRe :
      (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re =
        (periodicInnerProduct f f).re + (periodicInnerProduct f g).re +
          (periodicInnerProduct g f).re + (periodicInnerProduct g g).re := by
    rw [periodicInnerProduct_add_self f g]
    simp [Complex.add_re, add_assoc, add_left_comm, add_comm]
  have hSelfF : (periodicInnerProduct f f).re = periodicL2Norm f ^ (2 : ℕ) :=
    periodicInnerProduct_re_self_eq_sq_l2Norm f
  have hSelfG : (periodicInnerProduct g g).re = periodicL2Norm g ^ (2 : ℕ) :=
    periodicInnerProduct_re_self_eq_sq_l2Norm g
  have hCross :
      (periodicInnerProduct f g).re + (periodicInnerProduct g f).re ≤
        2 * (periodicL2Norm f * periodicL2Norm g) :=
    PeriodicL2.cross_re_sum_le_two_mul_norm f g
  rw [hExpandRe, hSelfF, hSelfG]
  calc
    periodicL2Norm f ^ (2 : ℕ) + (periodicInnerProduct f g).re +
        (periodicInnerProduct g f).re + periodicL2Norm g ^ (2 : ℕ)
        ≤ periodicL2Norm f ^ (2 : ℕ) +
            2 * (periodicL2Norm f * periodicL2Norm g) + periodicL2Norm g ^ (2 : ℕ) := by
              linarith
    _ = (periodicL2Norm f + periodicL2Norm g) ^ (2 : ℕ) := by
          ring

/-- The L² norm of a pointwise sum is at most the sum of the L² norms. -/
lemma periodicL2Norm_add_le
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm (addPeriodicFunction f g) ≤ periodicL2Norm f + periodicL2Norm g := by
  have hSumNonneg : 0 ≤ periodicL2Norm f + periodicL2Norm g := by
    unfold periodicL2Norm
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSquareBound :
      (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re ≤
        (periodicL2Norm f + periodicL2Norm g) ^ (2 : ℕ) :=
    PeriodicL2.re_add_self_le_sq_sum_norm f g
  have hSqrtLe :
      Real.sqrt (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re ≤
        periodicL2Norm f + periodicL2Norm g :=
    (Real.sqrt_le_iff).2 ⟨hSumNonneg, hSquareBound⟩
  simpa [periodicL2Norm] using hSqrtLe

/-- Vanishing of the integral pairing is preserved by swapping its arguments. -/
lemma periodicInnerProduct_swap_eq_zero
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    periodicInnerProduct g f = 0 := by
  calc
    periodicInnerProduct g f = star (periodicInnerProduct f g) :=
      periodicInnerProduct_hermitian f g
    _ = 0 := by simp [hfg]

/-- For orthogonal functions the real parts of the cross pairings sum to zero. -/
private lemma PeriodicL2.cross_re_sum_eq_zero
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    (periodicInnerProduct f g).re + (periodicInnerProduct g f).re = 0 := by
  have hgf : periodicInnerProduct g f = 0 :=
    periodicInnerProduct_swap_eq_zero f g hfg
  simp [hfg, hgf]

/-- The real self-pairing of an orthogonal sum equals the sum of the squared L² norms. -/
private lemma PeriodicL2.re_add_self_eq_sum_sq_of_orthogonal
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re =
      periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ) := by
  have hExpandRe :
      (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re =
        (periodicInnerProduct f f).re + (periodicInnerProduct f g).re +
          (periodicInnerProduct g f).re + (periodicInnerProduct g g).re := by
    rw [periodicInnerProduct_add_self f g]
    simp [Complex.add_re, add_assoc, add_left_comm, add_comm]
  have hSelfF : (periodicInnerProduct f f).re = periodicL2Norm f ^ (2 : ℕ) :=
    periodicInnerProduct_re_self_eq_sq_l2Norm f
  have hSelfG : (periodicInnerProduct g g).re = periodicL2Norm g ^ (2 : ℕ) :=
    periodicInnerProduct_re_self_eq_sq_l2Norm g
  have hCrossZero :
      (periodicInnerProduct f g).re + (periodicInnerProduct g f).re = 0 :=
    PeriodicL2.cross_re_sum_eq_zero f g hfg
  rw [hExpandRe, hSelfF, hSelfG]
  calc
    periodicL2Norm f ^ (2 : ℕ) + (periodicInnerProduct f g).re +
        (periodicInnerProduct g f).re + periodicL2Norm g ^ (2 : ℕ)
        = periodicL2Norm f ^ (2 : ℕ) +
            ((periodicInnerProduct f g).re + (periodicInnerProduct g f).re) +
            periodicL2Norm g ^ (2 : ℕ) := by ring
    _ = periodicL2Norm f ^ (2 : ℕ) + 0 + periodicL2Norm g ^ (2 : ℕ) := by
          rw [hCrossZero]
    _ = periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ) := by ring

/-- The squared L² norm of a sum of orthogonal functions equals the sum of their squared L² norms. -/
lemma periodicL2Norm_pythagoras
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    periodicL2Norm (addPeriodicFunction f g) ^ (2 : ℕ) =
      periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ) := by
  calc
    periodicL2Norm (addPeriodicFunction f g) ^ (2 : ℕ)
        = (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re :=
          (periodicInnerProduct_re_self_eq_sq_l2Norm (addPeriodicFunction f g)).symm
    _ = periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ) :=
          PeriodicL2.re_add_self_eq_sum_sq_of_orthogonal f g hfg

/-- The squared norm of a scalar multiple is the squared scalar norm times the original squared norm. -/
private lemma PeriodicL2.normSq_smul_apply
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    Complex.normSq ((smulPeriodicFunction c f).1 x) =
      (‖c‖ ^ (2 : ℕ)) * Complex.normSq (f.1 x) := by
  calc
    Complex.normSq ((smulPeriodicFunction c f).1 x)
        = Complex.normSq (c * f.1 x) := by
            simp [smulPeriodicFunction]
    _ = Complex.normSq c * Complex.normSq (f.1 x) := by
          rw [Complex.normSq_mul]
    _ = (‖c‖ ^ (2 : ℕ)) * Complex.normSq (f.1 x) := by
          simp [Complex.normSq_eq_norm_sq]

/-- The real part of the self-pairing is nonnegative. -/
private lemma PeriodicL2.re_self_nonneg
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    0 ≤ (periodicInnerProduct f f).re :=
  (periodicInnerProduct_positivity f).1

/-- The real self-pairing of a scalar multiple scales by the square of the scalar norm. -/
lemma periodicInnerProduct_re_smul_self
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct (smulPeriodicFunction c f) (smulPeriodicFunction c f)).re =
      (‖c‖ ^ (2 : ℕ)) * (periodicInnerProduct f f).re := by
  calc
    (periodicInnerProduct (smulPeriodicFunction c f) (smulPeriodicFunction c f)).re
        = ∫ x in (0 : ℝ)..1, Complex.normSq ((smulPeriodicFunction c f).1 x) := by
            rw [periodicInnerProduct_re_eq_intervalIntegral_normSq]
    _ = ∫ x in (0 : ℝ)..1, (‖c‖ ^ (2 : ℕ)) * Complex.normSq (f.1 x) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with x hx
          rw [PeriodicL2.normSq_smul_apply]
    _ = (‖c‖ ^ (2 : ℕ)) * ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x) := by
          rw [intervalIntegral.integral_const_mul]
    _ = (‖c‖ ^ (2 : ℕ)) * (periodicInnerProduct f f).re := by
          rw [← periodicInnerProduct_re_eq_intervalIntegral_normSq]

/-- The square root of a squared complex norm times a nonnegative real factors as the norm times the square root. -/
private lemma PeriodicL2.sqrt_norm_sq_mul
    (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt ((‖c‖ ^ (2 : ℕ)) * t) = ‖c‖ * Real.sqrt t := by
  calc
    Real.sqrt ((‖c‖ ^ (2 : ℕ)) * t)
        = Real.sqrt (t * (‖c‖ ^ (2 : ℕ))) := by ring
    _ = Real.sqrt t * Real.sqrt (‖c‖ ^ (2 : ℕ)) := by
          rw [Real.sqrt_mul ht]
    _ = Real.sqrt t * ‖c‖ := by
          rw [Real.sqrt_sq_eq_abs]
          simp [abs_of_nonneg (norm_nonneg c)]
    _ = ‖c‖ * Real.sqrt t := by ring

/-- Scalar multiplication scales the L² norm by the absolute value of the scalar. -/
lemma periodicL2Norm_smul
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm (smulPeriodicFunction c f) = ‖c‖ * periodicL2Norm f := by
  have hReNonneg : 0 ≤ (periodicInnerProduct f f).re :=
    PeriodicL2.re_self_nonneg f
  unfold periodicL2Norm
  rw [periodicInnerProduct_re_smul_self]
  simpa using PeriodicL2.sqrt_norm_sq_mul c hReNonneg

/-- The product of one continuous periodic function and the conjugate of another is integrable on the closed unit interval. -/
lemma periodicInnerProduct_integrableOn_integrand
    (u v : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    MeasureTheory.IntegrableOn (fun x : ℝ => u.1 x * star (v.1 x)) (Set.Icc (0 : ℝ) 1) := by
  exact (u.2.1.mul (continuous_star.comp v.2.1)).integrableOn_Icc

/-- The pairing integrand distributes over pointwise addition in its first argument. -/
private lemma PeriodicL2.add_integrand_expand
    (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    ((f.1 + g.1) x) * star (h.1 x) =
      f.1 x * star (h.1 x) + g.1 x * star (h.1 x) := by
  simp [add_mul]

/-- A scalar factors out of the first argument of the pairing integrand. -/
private lemma PeriodicL2.smul_integrand_factor
    (c : ℂ) (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    (c • f.1) x * star (g.1 x) = c * (f.1 x * star (g.1 x)) := by
  simp [mul_assoc]

/-- The constant periodic function evaluates to one at every real argument. -/
lemma constOnePeriodicFunction_apply (x : ℝ) : constOnePeriodicFunction.1 x = 1 := rfl

/-- The first Fourier mode evaluates to its defining complex exponential. -/
lemma expTwoPiIPeriodicFunction_apply (x : ℝ) :
    expTwoPiIPeriodicFunction.1 x = Complex.exp (2 * Real.pi * Complex.I * x) := rfl

/-- Pointwise addition of periodic functions evaluates to the sum of their values. -/
lemma addPeriodicFunction_apply
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    (addPeriodicFunction f g).1 x = f.1 x + g.1 x := rfl

/-- Scalar multiplication of a periodic function evaluates to the scalar times its value. -/
lemma smulPeriodicFunction_apply
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    (smulPeriodicFunction c f).1 x = c * f.1 x := rfl

namespace PeriodicL2

/-- The integral pairing is additive in its first argument. -/
lemma inner_add_left (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct (addPeriodicFunction f g) h =
      periodicInnerProduct f h + periodicInnerProduct g h := by
  have hIntF :
      MeasureTheory.IntegrableOn (fun x : ℝ => f.1 x * star (h.1 x)) (Set.Icc (0 : ℝ) 1) :=
    periodicInnerProduct_integrableOn_integrand f h
  have hIntG :
      MeasureTheory.IntegrableOn (fun x : ℝ => g.1 x * star (h.1 x)) (Set.Icc (0 : ℝ) 1) :=
    periodicInnerProduct_integrableOn_integrand g h
  calc
    periodicInnerProduct (addPeriodicFunction f g) h
        = ∫ x in Set.Icc (0 : ℝ) 1, (f.1 + g.1) x * star (h.1 x) := rfl
    _ = ∫ x in Set.Icc (0 : ℝ) 1, (f.1 x * star (h.1 x) + g.1 x * star (h.1 x)) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with x
          exact PeriodicL2.add_integrand_expand f g h x
    _ = (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (h.1 x)) +
          (∫ x in Set.Icc (0 : ℝ) 1, g.1 x * star (h.1 x)) := by
          simpa using
            (MeasureTheory.integral_add
              (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) hIntF hIntG)
    _ = periodicInnerProduct f h + periodicInnerProduct g h := rfl

/-- The integral pairing is complex linear under scaling in its first argument. -/
lemma inner_smul_left (c : ℂ) (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct (smulPeriodicFunction c f) g = c * periodicInnerProduct f g := by
  calc
    periodicInnerProduct (smulPeriodicFunction c f) g
        = ∫ x in Set.Icc (0 : ℝ) 1, (c • f.1) x * star (g.1 x) := rfl
    _ = ∫ x in Set.Icc (0 : ℝ) 1, c * (f.1 x * star (g.1 x)) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with x
          exact PeriodicL2.smul_integrand_factor c f g x
    _ = c * (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) := by
          simpa using
            (MeasureTheory.integral_const_mul
              (μ := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) c
              (fun x : ℝ => f.1 x * star (g.1 x)))
    _ = c * periodicInnerProduct f g := by rfl

/-- The integral pairing is additive in its second argument. -/
lemma inner_add_right (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct f (addPeriodicFunction g h) =
      periodicInnerProduct f g + periodicInnerProduct f h := by
  rw [periodicInnerProduct_hermitian (addPeriodicFunction g h) f, inner_add_left, star_add,
    ← periodicInnerProduct_hermitian g f, ← periodicInnerProduct_hermitian h f]

/-- Scaling the second argument conjugates the scalar in the integral pairing. -/
lemma inner_smul_right (c : ℂ) (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct f (smulPeriodicFunction c g) =
      star c * periodicInnerProduct f g := by
  rw [periodicInnerProduct_hermitian (smulPeriodicFunction c g) f, inner_smul_left, star_mul',
    ← periodicInnerProduct_hermitian g f]

/-- For continuous one-periodic complex functions, the integral pairing over the closed unit
interval is additive and complex linear under scaling in its first argument. -/
lemma inner_linearity_first
    (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (c : ℂ) :
    periodicInnerProduct (addPeriodicFunction f g) h =
      periodicInnerProduct f h + periodicInnerProduct g h ∧
      periodicInnerProduct (smulPeriodicFunction c f) g = c * periodicInnerProduct f g :=
  ⟨inner_add_left f g h, inner_smul_left c f g⟩

/-- For continuous one-periodic complex functions, the integral pairing over the closed unit
interval is additive and conjugate linear under scaling in its second argument. -/
lemma inner_antilinearity_second
    (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (c : ℂ) :
    periodicInnerProduct f (addPeriodicFunction g h) =
      periodicInnerProduct f g + periodicInnerProduct f h ∧
      periodicInnerProduct f (smulPeriodicFunction c g) = star c * periodicInnerProduct f g :=
  ⟨inner_add_right f g h, inner_smul_right c f g⟩

/-- A nonzero continuous one-periodic complex function has strictly positive `L^2` norm. -/
lemma norm_pos_of_nonzero
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    0 < periodicL2Norm f :=
  Real.sqrt_pos.2 (periodicInnerProduct_re_pos_of_nonzero f hne)

end PeriodicL2
