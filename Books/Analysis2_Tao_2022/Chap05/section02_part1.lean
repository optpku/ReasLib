module

public import ReasLib.Analysis.Fourier.PeriodicL2

@[expose] public section

section Chap05
section Section02

/- Definition 5.2.1 (Inner product): for `f, g ∈ C(ℝ/ℤ;ℂ)` (modeled as continuous,
`ℤ`-periodic functions `ℝ → ℂ`), define
`⟪f, g⟫ = ∫ x in [0,1], f x * conj (g x) dx`. -/
#check (periodicInnerProduct :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    ℂ)

/- Orthogonality for continuous, `1`-periodic complex-valued functions. -/
#check (periodicOrthogonal :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    Prop)

/- The `L^2` metric on continuous, `1`-periodic complex-valued functions. -/
#check (periodicL2Metric :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    ℝ)

/-- Definition 5.2.2 (Orthogonality and the `L^2` metric): for
`f, g ∈ C(ℝ/ℤ;ℂ)` (modeled as continuous, `1`-periodic functions `ℝ → ℂ`),
(i) `f` and `g` are orthogonal iff `⟪f, g⟫ = 0`; and
(ii) `d_{L^2}(f,g) = (∫_[0,1] ‖f(x) - g(x)‖^2 dx)^(1/2)`. -/
noncomputable def periodicOrthogonalityAndL2Metric :
    ({h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} →
      {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} → Prop) ×
    ({h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} →
      {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} → ℝ) :=
  (periodicOrthogonal, periodicL2Metric)

/- Definition 5.2.3 (`L^2`-convergence): for a sequence `(f_n)` in
`C(ℝ/ℤ;ℂ)` and `f ∈ C(ℝ/ℤ;ℂ)`, `(f_n)` converges to `f` in `L^2` when
`d_{L^2}(f_n, f) → 0` as `n → ∞`. -/
#check (periodicL2ConvergesTo :
    ∀ (fSeq : ℕ → {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    Prop)

/- The constant function `x ↦ 1` is continuous and `1`-periodic. -/
#check (continuous_periodic_constOne :
    Continuous (fun _ : ℝ => (1 : ℂ)) ∧ Function.Periodic (fun _ : ℝ => (1 : ℂ)) 1)

/- The function `x ↦ exp(2πix)` is continuous and `1`-periodic. -/
#check (continuous_periodic_expTwoPiI :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) 1)

/- The `1`-periodic function induced by the constant function `x ↦ 1`. -/
#check (constOnePeriodicFunction :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})

/- The `1`-periodic function induced by `x ↦ exp(2πix)`. -/
#check (expTwoPiIPeriodicFunction :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})

/- Helper for Example 5.2.3: rewrite the integrand as an exponential with negative coefficient.
The completed calculation is private as `PeriodicL2.exp_integrand_rewrite` in the imported owner. -/

/- Helper for Example 5.2.3: the exponential coefficient is nonzero.
The completed calculation is private as `PeriodicL2.neg_two_pi_I_ne_zero` in the imported owner. -/

/- Helper for Example 5.2.3: the endpoint value `exp(-2πi)` equals `1`.
The completed calculation is private as `PeriodicL2.exp_neg_two_pi_I_eq_one` in the imported owner. -/

/- Helper for Example 5.2.3: the relevant exponential integral on `[0,1]` vanishes.
The completed calculation is private as `PeriodicL2.integral_exp_neg_two_pi_I_eq_zero` in the imported owner. -/

/- Example 5.2.3: let `f(x) = 1` and `g(x) = exp(2πix)`. Then `⟪f, g⟫ = 0`. -/
#check (periodicInnerProduct_constOne_expTwoPiI :
    periodicInnerProduct constOnePeriodicFunction expTwoPiIPeriodicFunction = 0)

/- The `L^2` norm on continuous, `1`-periodic complex-valued functions induced by
the inner product `⟪f, g⟫ = ∫_[0,1] f \overline{g}`. -/
#check (periodicL2Norm :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    ℝ)

/- Helper for Example 5.2.6: the self-inner-product integrand is identically `1`.
The completed calculation is private as `PeriodicL2.exp_mul_conj_exp_eq_one` in the imported owner. -/

/- Helper for Example 5.2.6: the self-inner product of `exp(2πix)` equals `1`. -/
#check (periodicInnerProduct_expTwoPiI_self :
    periodicInnerProduct expTwoPiIPeriodicFunction expTwoPiIPeriodicFunction = (1 : ℂ))

/- Helper for Example 5.2.6: the real part of the self-inner product is `1`.
The completed calculation is private as `PeriodicL2.exp_self_inner_re_eq_one` in the imported owner. -/

/- Example 5.2.6: for `f(x) = exp(2πix)`, one has `‖f‖_2 = 1`. -/
#check (expTwoPiIPeriodicFunction_l2Norm_eq_one :
    periodicL2Norm expTwoPiIPeriodicFunction = 1)

/- Helper for Lemma 5.2.7a: rewrite `Re ⟪f,f⟫` as an interval integral of `normSq`. -/
#check (helperForLemma_5_2_5b_re_eq_intervalIntegral_normSq :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    (periodicInnerProduct f f).re = ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x))

/- Helper for Lemma 5.2.7a: a nonzero periodic function is nonzero at some point
of the unit interval. -/
#check (periodicFunction_exists_nonzero_in_unit_interval :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0),
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0)

/- Helper for Lemma 5.2.7a: if a periodic function is nonzero, then `Re ⟪f,f⟫` is
strictly positive. -/
#check (periodicInnerProduct_re_pos_of_nonzero :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0),
    0 < (periodicInnerProduct f f).re)

/- Helper for Lemma 5.2.7a: vanishing real part of the self-inner product is
equivalent to the function being zero. -/
#check (periodicInnerProduct_re_eq_zero_iff :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    (periodicInnerProduct f f).re = 0 ↔ f.1 = 0)

/- Helper for Lemma 5.2.7a: `‖f‖_2 = 0` is equivalent to vanishing real part of
the self-inner product.
The completed calculation is private as `PeriodicL2.norm_eq_zero_iff_re_self_eq_zero` in the imported owner. -/

/- Lemma 5.2.7a (Basic properties of `‖·‖_2` (a), non-degeneracy): for
`f ∈ C(ℝ/ℤ; ℂ)` (modeled as a continuous, `1`-periodic function `ℝ → ℂ`),
`‖f‖_2 = 0` iff `f` is the zero function. -/
#check (periodicL2Norm_eq_zero_iff :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    periodicL2Norm f = 0 ↔ f.1 = 0)

/- Helper for Lemma 5.2.7b: continuity on `[0,1]` gives `L²` membership on the restricted measure.
The completed calculation is private as `PeriodicL2.memLp_two_restrict_unit_interval` in the imported owner. -/

/- Helper for Lemma 5.2.7b: pointwise norm of the inner-product integrand factors.
The completed calculation is private as `PeriodicL2.norm_integrand_eq_mul_norm` in the imported owner. -/

/- Helper for Lemma 5.2.7b: Hölder with `p = q = 2` on `[0,1]` for norm-products.
The completed calculation is private as `PeriodicL2.integral_mul_norm_le_l2_factors` in the imported owner. -/

/- Helper for Lemma 5.2.7b: each Hölder `L²` factor is exactly `periodicL2Norm`.
The completed calculation is private as `PeriodicL2.integral_rpow_factor_eq_norm` in the imported owner. -/

/- Lemma 5.2.7b (Basic properties of `‖·‖_2` (b), Cauchy--Schwarz): for
`f, g ∈ C(ℝ/ℤ; ℂ)` (modeled as continuous, `1`-periodic functions `ℝ → ℂ`),
`|⟪f, g⟫| ≤ ‖f‖_2 ‖g‖_2`. -/
#check (periodicInnerProduct_abs_le_periodicL2Norm_mul :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    ‖periodicInnerProduct f g‖ ≤ periodicL2Norm f * periodicL2Norm g)

/- Helper for Lemma 5.2.5a: swapping the two arguments in the integrand gives
its complex conjugate pointwise.
The completed calculation is private as `PeriodicL2.swap_integrand_eq_conj` in the imported owner. -/

/- Helper for Lemma 5.2.5a: conjugation commutes with integration over `[0,1]`.
The completed calculation is private as `PeriodicL2.integral_conj_integrand` in the imported owner. -/

/- Lemma 5.2.5a (Properties of the inner product (a), Hermitian): if
`f, g ∈ C(ℝ/ℤ; ℂ)` (modeled as continuous, `1`-periodic functions `ℝ → ℂ`), then
`⟪g, f⟫ = \overline{⟪f, g⟫}`. -/
#check (periodicInnerProduct_hermitian :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    periodicInnerProduct g f = star (periodicInnerProduct f g))

/- Helper for Lemma 5.2.5b: rewrite `⟪f,f⟫` as the integral of `normSq`. -/
#check (periodicInnerProduct_self_eq_setIntegral_normSq :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    periodicInnerProduct f f =
      ∫ x in Set.Icc (0 : ℝ) 1, ((Complex.normSq (f.1 x) : ℝ) : ℂ))

/- Helper for Lemma 5.2.5b: the real part of `⟪f,f⟫` is an interval integral
of `normSq`. -/
#check (helperForLemma_5_2_5b_re_eq_intervalIntegral_normSq :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    (periodicInnerProduct f f).re = ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x))

/- Helper for Lemma 5.2.5b: a nonzero periodic function is nonzero at some point
in one fundamental domain. -/
#check (periodicFunction_exists_nonzero_in_unit_interval :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0),
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0)

/- Helper for Lemma 5.2.5b: a nonzero value on `[0,1]` forces strict
positivity of `Re ⟪f,f⟫`.
The completed calculation is private as `PeriodicL2.re_self_pos_of_exists_nonzero` in the imported owner. -/

/- Helper for Lemma 5.2.5b: the imaginary part of `⟪f,f⟫` vanishes.
The completed calculation is private as `PeriodicL2.self_inner_im_eq_zero` in the imported owner. -/

/- Lemma 5.2.5b (Properties of the inner product (b), Positivity): if
`f ∈ C(ℝ/ℤ; ℂ)` (modeled as a continuous, `1`-periodic function `ℝ → ℂ`), then
`⟪f, f⟫` is real and nonnegative, and `⟪f, f⟫ = 0` iff `f` is the zero function. -/
#check (periodicInnerProduct_positivity :
    ∀ (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    (0 : ℝ) ≤ (periodicInnerProduct f f).re ∧
      (periodicInnerProduct f f).im = 0 ∧
      (periodicInnerProduct f f = 0 ↔ f.1 = 0))

/- The sum of two continuous, `1`-periodic complex-valued functions is continuous and
`1`-periodic. -/
#check (continuous_periodic_add :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    Continuous (f.1 + g.1) ∧ Function.Periodic (f.1 + g.1) 1)

/- A scalar multiple of a continuous, `1`-periodic complex-valued function is continuous
and `1`-periodic. -/
#check (continuous_periodic_smul :
    ∀ (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    Continuous (c • f.1) ∧ Function.Periodic (c • f.1) 1)

/- The pointwise sum in `C(ℝ/ℤ; ℂ)` modeled as continuous, `1`-periodic functions
`ℝ → ℂ`. -/
#check (addPeriodicFunction :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})

/- Scalar multiplication in `C(ℝ/ℤ; ℂ)` modeled as continuous, `1`-periodic functions
`ℝ → ℂ`. -/
#check (smulPeriodicFunction :
    ∀ (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})

/- Helper for Lemma 5.2.7c: pointwise expansion of
`(f + g) * conj (f + g)`.
The completed calculation is private as `PeriodicL2.add_self_integrand_expand` in the imported owner. -/

/- Helper for Lemma 5.2.7c: expansion of `⟪f + g, f + g⟫` into diagonal and
cross terms. -/
#check (periodicInnerProduct_add_self :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g) =
      periodicInnerProduct f f + periodicInnerProduct f g +
        periodicInnerProduct g f + periodicInnerProduct g g)

/- Helper for Lemma 5.2.7c: diagonal terms satisfy
`Re ⟪u, u⟫ = ‖u‖_2^2`. -/
#check (helperForLemma_5_2_7c_re_self_eq_sq_l2Norm :
    ∀ (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    (periodicInnerProduct u u).re = periodicL2Norm u ^ (2 : ℕ))

/- Helper for Lemma 5.2.7c: the real parts of the cross terms are bounded by
`2 ‖f‖_2 ‖g‖_2`.
The completed calculation is private as `PeriodicL2.cross_re_sum_le_two_mul_norm` in the imported owner. -/

/- Helper for Lemma 5.2.7c: the real part of `⟪f+g, f+g⟫` is bounded by
`(‖f‖_2 + ‖g‖_2)^2`.
The completed calculation is private as `PeriodicL2.re_add_self_le_sq_sum_norm` in the imported owner. -/

/- Lemma 5.2.7c (Basic properties of `‖·‖_2` (c), triangle inequality): for
`f, g ∈ C(ℝ/ℤ; ℂ)` (modeled as continuous, `1`-periodic functions `ℝ → ℂ`),
`‖f + g‖_2 ≤ ‖f‖_2 + ‖g‖_2`. -/
#check (periodicL2Norm_add_le :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    periodicL2Norm (addPeriodicFunction f g) ≤ periodicL2Norm f + periodicL2Norm g)

/- Helper for Lemma 5.2.7d: orthogonality is preserved when swapping arguments
by Hermitian symmetry. -/
#check (periodicInnerProduct_swap_eq_zero :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0),
    periodicInnerProduct g f = 0)

/- Helper for Lemma 5.2.7d: the sum of the real parts of the two cross terms
vanishes under orthogonality.
The completed calculation is private as `PeriodicL2.cross_re_sum_eq_zero` in the imported owner. -/

/- Helper for Lemma 5.2.7d: the real part of `⟪f+g, f+g⟫` equals the sum of
the squared `L^2` norms when `⟪f, g⟫ = 0`.
The completed calculation is private as `PeriodicL2.re_add_self_eq_sum_sq_of_orthogonal` in the imported owner. -/

/- Lemma 5.2.7d (Basic properties of `‖·‖_2` (d), Pythagoras): for
`f, g ∈ C(ℝ/ℤ; ℂ)` (modeled as continuous, `1`-periodic functions `ℝ → ℂ`),
if `⟪f, g⟫ = 0`, then `‖f + g‖_2^2 = ‖f‖_2^2 + ‖g‖_2^2`. -/
#check (periodicL2Norm_pythagoras :
    ∀ (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0),
    periodicL2Norm (addPeriodicFunction f g) ^ (2 : ℕ) =
      periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ))

/- Helper for Lemma 5.2.7e: pointwise scaling of `normSq` under scalar multiplication.
The completed calculation is private as `PeriodicL2.normSq_smul_apply` in the imported owner. -/

/- Helper for Lemma 5.2.7e: nonnegativity of the real part of `⟪f,f⟫`.
The completed calculation is private as `PeriodicL2.re_self_nonneg` in the imported owner. -/

/- Helper for Lemma 5.2.7e: the real part of `⟪cf,cf⟫` scales by `‖c‖²`. -/
#check (periodicInnerProduct_re_smul_self :
    ∀ (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    (periodicInnerProduct (smulPeriodicFunction c f) (smulPeriodicFunction c f)).re =
      (‖c‖ ^ (2 : ℕ)) * (periodicInnerProduct f f).re)

/- Helper for Lemma 5.2.7e: pull `‖c‖²` out of a square root.
The completed calculation is private as `PeriodicL2.sqrt_norm_sq_mul` in the imported owner. -/

/- Lemma 5.2.7e (Basic properties of `‖·‖_2` (e), homogeneity): for
`f ∈ C(ℝ/ℤ; ℂ)` (modeled as a continuous, `1`-periodic function `ℝ → ℂ`) and
`c ∈ ℂ`, `‖cf‖_2 = ‖c‖ ‖f‖_2`. -/
#check (periodicL2Norm_smul :
    ∀ (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    periodicL2Norm (smulPeriodicFunction c f) = ‖c‖ * periodicL2Norm f)

/- Helper for Lemma 5.2.5c: the product integrand defining `⟪u, v⟫` is integrable
on `[0,1]`. -/
#check (helperForLemma_5_2_5c_integrableOn_mul_star :
    ∀ (u v : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}),
    MeasureTheory.IntegrableOn (fun x : ℝ => u.1 x * star (v.1 x)) (Set.Icc (0 : ℝ) 1))

/- Helper for Lemma 5.2.5c: expand the additive integrand pointwise. -/
#check (helperForLemma_5_2_5c_addIntegrand_expand :
    ∀ (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ),
    ((f.1 + g.1) x) * star (h.1 x) =
      f.1 x * star (h.1 x) + g.1 x * star (h.1 x))

/- Helper for Lemma 5.2.5c: factor a scalar from the first-slot integrand. -/
#check (helperForLemma_5_2_5c_smulIntegrand_factor :
    ∀ (c : ℂ) (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ),
    (c • f.1) x * star (g.1 x) = c * (f.1 x * star (g.1 x)))

end Section02
end Chap05
