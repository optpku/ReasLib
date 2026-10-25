module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import ReasLib.Analysis.Calculus.IsolatedZeros
public import ReasLib.Analysis.Complex.Polar
public import ReasLib.Analysis.Complex.Trigonometric
public import ReasLib.Analysis.Weierstrass

@[expose] public section

section Chap04
section Section07

/-- Definition 4.7.1 (Trigonometric functions): for each `z : ℂ`,
`cos z = (exp (i z) + exp (-i z)) / 2` and
`sin z = (exp (i z) - exp (-i z)) / (2i)`. -/
theorem complex_trigonometric_function_definitions (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z))) / (2 : ℂ) ∧
    Complex.sin z = (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) /
      ((2 : ℂ) * Complex.I) := by
  constructor
  · simp [Complex.cos, mul_comm]
  · simp [Complex.sin, div_eq_mul_inv, Complex.inv_I, mul_comm, mul_left_comm, mul_assoc]
    ring

/-- Proposition 4.7.1 (Reality and absolute convergence on `ℝ`): for every `x : ℝ`,
the series `∑' n, (-1)^n * x^(2n) / (2n)!` and `∑' n, (-1)^n * x^(2n+1) / (2n+1)!`
converge absolutely. Consequently, defining `cos(x)` and `sin(x)` by these series
gives real-valued quantities for each real input. -/
theorem real_trigonometric_series_absolutely_convergent (x : ℝ) :
    let a : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)
    let b : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ)
    Summable (fun n : ℕ => |a n|) ∧
    Summable (fun n : ℕ => |b n|) ∧
    Summable a ∧ Summable b := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [abs_mul, abs_div, abs_pow] using (Real.hasSum_cosh |x|).summable
  · simpa [abs_mul, abs_div, abs_pow] using (Real.hasSum_sinh |x|).summable
  · simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using (Real.hasSum_cos x).summable
  · simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using (Real.hasSum_sin x).summable

/-- Helper for Proposition 4.7.2: an eventual punctured-neighborhood property yields a
positive radius with the textbook `0 < |y - x₀| < c` form. -/
lemma helperForProposition_4_7_2_radius_from_eventually_punctured
    (x₀ : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), P y) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → P y := by
  rcases (Metric.mem_nhdsWithin_iff.mp hP) with ⟨c, hc_pos, hc_subset⟩
  refine ⟨c, hc_pos, ?_⟩
  intro y hy
  rcases hy with ⟨hy_pos, hy_lt⟩
  have hy_ball : y ∈ Metric.ball x₀ c := by
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [abs_sub_comm] using hy_lt
  have hy_ne : y ≠ x₀ := by
    exact sub_ne_zero.mp (abs_pos.mp hy_pos)
  have hy_punctured : y ∈ ({x₀} : Set ℝ)ᶜ := by
    simp [hy_ne]
  exact hc_subset ⟨hy_ball, hy_punctured⟩

/- Proposition 4.7.2: If `f : ℝ → ℝ` is differentiable at `x₀`, with `f x₀ = 0`
and `f' x₀ ≠ 0`, then there exists `c > 0` such that for every `y : ℝ`,
`0 < |y - x₀| < c` implies `f y ≠ 0`. -/
#check (Real.isolated_zero_of_differentiableAt_deriv_ne_zero : ∀ (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_zero : f x₀ = 0)
    (hf_deriv_ne_zero : deriv f x₀ ≠ 0),
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → f y ≠ 0)

/-- Proposition 4.7.3: There exists a real number `c > 0` such that for every
real `x` with `0 < x < c`, one has `sin x ≠ 0`. -/
theorem exists_pos_radius_sine_ne_zero_right_of_zero :
    ∃ c > 0, ∀ x : ℝ, 0 < x ∧ x < c → Real.sin x ≠ 0 := by
  have hdiff : DifferentiableAt ℝ Real.sin 0 := (Real.hasDerivAt_sin 0).differentiableAt
  have hderiv_ne_zero : deriv Real.sin 0 ≠ 0 := by
    rw [(Real.hasDerivAt_sin 0).deriv]
    simp [Real.cos_zero]
  rcases
    Real.isolated_zero_of_differentiableAt_deriv_ne_zero
      Real.sin 0 hdiff Real.sin_zero hderiv_ne_zero with ⟨c, hc_pos, hc_nonzero⟩
  refine ⟨c, hc_pos, ?_⟩
  intro x hx
  rcases hx with ⟨hx_pos, hx_lt⟩
  have hx_abs : |x - 0| = x := by
    simpa using (abs_of_pos hx_pos)
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hx_abs_pos : 0 < |x - 0| := by
    have : 0 < |x| := abs_pos.mpr hx_ne
    simpa using this
  have hx_abs_lt : |x - 0| < c := by
    calc
      |x - 0| = x := hx_abs
      _ < c := hx_lt
  have hx_punctured : 0 < |x - 0| ∧ |x - 0| < c := by
    constructor
    · exact hx_abs_pos
    · exact hx_abs_lt
  exact hc_nonzero x hx_punctured

/-- Theorem 4.7.1: For every real number `x`, one has
`sin(x)^2 + cos(x)^2 = 1`; in particular `sin(x), cos(x) ∈ [-1, 1]`. -/
theorem real_sine_cosine_pythagorean_identity_and_bounds (x : ℝ) :
    Real.sin x ^ 2 + Real.cos x ^ 2 = 1 ∧
    Real.sin x ∈ Set.Icc (-1) 1 ∧
    Real.cos x ∈ Set.Icc (-1) 1 := by
  refine ⟨Real.sin_sq_add_cos_sq x, ?_⟩
  exact ⟨Real.sin_mem_Icc x, Real.cos_mem_Icc x⟩

/-- Theorem 4.7.2: For every real number `x`,
`(Real.sin)'(x) = Real.cos x` and `(Real.cos)'(x) = -Real.sin x`. -/

theorem real_sine_cosine_derivative_formulas (x : ℝ) :
    deriv Real.sin x = Real.cos x ∧
    deriv Real.cos x = -Real.sin x := by
  constructor
  · exact (Real.hasDerivAt_sin x).deriv
  · exact (Real.hasDerivAt_cos x).deriv

/-- Theorem 4.7.3: For every real number `x`,
`sin(-x) = -sin(x)` and `cos(-x) = cos(x)`. -/
theorem real_sine_odd_and_cosine_even (x : ℝ) :
    Real.sin (-x) = -Real.sin x ∧
    Real.cos (-x) = Real.cos x := by
  constructor
  · simp [Real.sin_neg]
  · simp [Real.cos_neg]

/-- Theorem 4.7.4: For all real numbers `x, y`,
`cos(x + y) = cos(x)cos(y) - sin(x)sin(y)` and
`sin(x + y) = sin(x)cos(y) + cos(x)sin(y)`. -/
theorem real_sine_cosine_addition_formulas (x y : ℝ) :
    Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y ∧
    Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  constructor
  · simpa using Real.cos_add x y
  · simpa using Real.sin_add x y

/-- Theorem 4.7.5: We have `sin(0) = 0` and `cos(0) = 1`. -/
theorem real_sine_and_cosine_at_zero :
    Real.sin 0 = 0 ∧ Real.cos 0 = 1 := by
  constructor
  · simp
  · simp

/-- Lemma 4.7.1: There exists a real number `x > 0` such that `sin x = 0`. -/
lemma exists_positive_real_with_sine_zero :
    ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 := by
  refine ⟨Real.pi, ?_⟩
  constructor
  · exact Real.pi_pos
  · simpa using Real.sin_pi

/-- Definition 4.7.2: Define `π` to be
`inf {x ∈ (0, ∞) : Real.sin x = 0}`. -/
noncomputable def firstPositiveSineZero : ℝ :=
  sInf {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0}

/-- Definition 4.7.3: The tangent function is the map
`tan : (-π/2, π/2) → ℝ` defined by `tan(x) = sin x / cos x`. -/
noncomputable def tangentFunction : Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2) → ℝ :=
  fun x => Real.sin x / Real.cos x

/-- Definition 4.7.4: Define `f : ℝ → ℝ` by
`f(x) = ∑' n = 1..∞, 4^{-n} * cos(32^n * π * x)`.
Equivalently (reindexing by `n : ℕ`),
`f(x) = ∑' n, (1 / 4^(n+1)) * cos(32^(n+1) * π * x)`. -/
noncomputable abbrev scaledCosineSeriesFunction : ℝ → ℝ := Weierstrass.function

/-- Helper for Theorem 4.7.7: the definition of `firstPositiveSineZero` agrees with `Real.pi`. -/
lemma helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi :
    firstPositiveSineZero = Real.pi := by
  exact Real.sInf_pos_sin_zero_eq_pi

/-- The scaled cosine function equals its defining series with the infimum-defined π. -/
theorem scaledCosineSeriesFunction_apply (x : ℝ) :
    scaledCosineSeriesFunction x = ∑' n : ℕ,
      (1 / (4 : ℝ) ^ (n + 1)) *
        Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x) := by
  simp only [scaledCosineSeriesFunction, Weierstrass.function,
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi, one_div]

/-- Proposition 4.7.8: Define `tan : (-π/2, π/2) → ℝ` by
`tan(x) = sin x / cos x`. Then `tan` is differentiable on `(-π/2, π/2)` and
`(d/dx) tan(x) = 1 + tan(x)^2` for `x ∈ (-π/2, π/2)`.
In particular, `tan` is strictly increasing on `(-π/2, π/2)`,
`lim_{x→(π/2)^-} tan(x) = +∞`, `lim_{x→(-π/2)^+} tan(x) = -∞`, and hence
`tan` is a bijection from `(-π/2, π/2)` onto `ℝ`. -/
theorem tangent_differentiableOn_deriv_strictMono_limits_and_bijective :
    DifferentiableOn ℝ (fun x : ℝ => Real.sin x / Real.cos x)
      (Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2)) ∧
    (∀ x ∈ Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2),
      deriv (fun y : ℝ => Real.sin y / Real.cos y) x =
        1 + (Real.sin x / Real.cos x) ^ 2) ∧
    StrictMonoOn (fun x : ℝ => Real.sin x / Real.cos x)
      (Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2)) ∧
    Filter.Tendsto (fun x : ℝ => Real.sin x / Real.cos x)
      (nhdsWithin (firstPositiveSineZero / 2) (Set.Iio (firstPositiveSineZero / 2))) Filter.atTop ∧
    Filter.Tendsto (fun x : ℝ => Real.sin x / Real.cos x)
      (nhdsWithin (-(firstPositiveSineZero / 2)) (Set.Ioi (-(firstPositiveSineZero / 2)))) Filter.atBot ∧
    Function.Bijective
      (fun x : Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2) =>
        Real.sin x.1 / Real.cos x.1) := by
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  rw [hpi]
  have htan_fun : (fun x : ℝ => Real.sin x / Real.cos x) = Real.tan := by
    funext x
    symm
    exact Real.tan_eq_sin_div_cos x
  have htan_subtype :
      (fun x : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) => Real.sin x.1 / Real.cos x.1) =
      (fun x : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) => Real.tan x.1) := by
    funext x
    symm
    exact Real.tan_eq_sin_div_cos x.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htan_fun]
    intro x hx
    exact (Real.differentiableAt_tan_of_mem_Ioo hx).differentiableWithinAt
  · intro x hx
    have hderiv : deriv Real.tan x = 1 + Real.tan x ^ 2 := by
      have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
      have hcos_ne : Real.cos x ≠ 0 := ne_of_gt hcos_pos
      have hcos_sq_ne : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
      have htan_sq : 1 + Real.tan x ^ 2 = 1 / Real.cos x ^ 2 := by
        apply (eq_div_iff hcos_sq_ne).2
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (Real.one_add_tan_sq_mul_cos_sq_eq_one hcos_ne)
      calc
        deriv Real.tan x = 1 / Real.cos x ^ 2 := (Real.hasDerivAt_tan_of_mem_Ioo hx).deriv
        _ = 1 + Real.tan x ^ 2 := by
          symm
          exact htan_sq
    simpa [htan_fun, Real.tan_eq_sin_div_cos] using hderiv
  · simpa [htan_fun] using Real.strictMonoOn_tan
  · simpa [htan_fun] using Real.tendsto_tan_pi_div_two
  · simpa [htan_fun] using Real.tendsto_tan_neg_pi_div_two
  · simpa [htan_subtype] using Real.tanOrderIso.bijective

/-- Proposition 4.7.9: Let `tan⁻¹ : ℝ → (-π/2, π/2)` be the inverse of
`tan : (-π/2, π/2) → ℝ`. Then `Real.arctan` is differentiable on `ℝ` and
for every `x : ℝ`, `(d/dx) arctan(x) = 1 / (1 + x^2)`. -/
theorem arctan_differentiable_and_deriv :
    Differentiable ℝ Real.arctan ∧
    ∀ x : ℝ, deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  exact ⟨Real.differentiable_arctan, fun x => (Real.hasDerivAt_arctan x).deriv⟩

/-- Proposition 4.7.10: For every real number `x` with `|x| < 1`,
the arctangent function has the power series expansion
`arctan x = ∑' n, (-1)^n * x^(2n+1) / (2n+1)`. -/
theorem arctan_eq_tsum_powerSeries_of_abs_lt_one
    {x : ℝ} (hx : |x| < 1) :
    Real.arctan x =
      ∑' n : ℕ, (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (2 * n + 1 : ℝ) := by
  have hnorm : ‖x‖ < 1 := by
    simpa [Real.norm_eq_abs] using hx
  have hsum :
      HasSum (fun n : ℕ => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (2 * n + 1 : ℝ))
        (Real.arctan x) := by
    simpa using Real.hasSum_arctan hnorm
  exact hsum.tsum_eq.symm

/-- Proposition 4.7.4: If `x, y : ℝ` satisfy `x^2 + y^2 = 1`, then there exists a unique
`θ ∈ (-π, π]` such that `sin θ = x` and `cos θ = y`. -/
theorem existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃! θ : ℝ,
      θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      Real.sin θ = x ∧ Real.cos θ = y := by
  simpa only [helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi] using
    Real.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one x y hxy

/- Proposition 4.7.5: if `r, s > 0` and `θ, α : ℝ` satisfy
`(r : ℂ) * exp(iθ) = (s : ℂ) * exp(iα)`, then `r = s` and
`θ = α + 2πk` for some `k : ℤ`. -/
#check (Complex.polar_exp_eq : ∀ (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))),
    r = s ∧ ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ))

/-- Proposition 4.7.6: for every nonzero complex number `z`, there exists a unique
pair `(r, θ)` with `r > 0` and `θ ∈ (-π, π]` (where `π` is `firstPositiveSineZero`)
such that `z = r * exp(iθ)`. -/
theorem complex_existsUnique_polar_coordinates_Ioc
    (z : ℂ) (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  simpa only [helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi] using
    Complex.existsUnique_polar_coordinates_Ioc z hz

/-- Theorem 4.7.6: for every real number `x`,
`exp(ix) = cos(x) + i sin(x)` and `exp(-ix) = cos(x) - i sin(x)`.
In particular, `cos(x) = Re(exp(ix))` and `sin(x) = Im(exp(ix))`. -/
theorem real_euler_formula_and_real_imag_parts (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) ∧
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) ∧
    Real.cos x = Complex.re (Complex.exp (Complex.I * (x : ℂ))) ∧
    Real.sin x = Complex.im (Complex.exp (Complex.I * (x : ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [mul_comm] using Complex.exp_ofReal_mul_I x
  · have hmul : -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I := by ring
    rw [hmul]
    simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using
      Complex.exp_mul_I (-(x : ℂ))
  · simpa [mul_comm] using (Complex.exp_ofReal_mul_I_re x).symm
  · simpa [mul_comm] using (Complex.exp_ofReal_mul_I_im x).symm

/-- Proposition 4.7.7 (de Moivre identities): for every `θ : ℝ` and `n : ℤ`,
`cos(nθ)` and `sin(nθ)` are the real and imaginary parts of
`(cos θ + i sin θ)^n`; equivalently,
`(cos θ + i sin θ)^n = cos(nθ) + i sin(nθ)`. -/
theorem de_moivre_identities_integer_powers (θ : ℝ) (n : ℤ) :
    Real.cos ((n : ℝ) * θ) =
      Complex.re (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    Real.sin ((n : ℝ) * θ) =
      Complex.im (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) =
      (Real.cos ((n : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
  have hpow : (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) =
      (Real.cos ((n : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
    simpa only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
      Complex.ofReal_intCast, mul_comm] using Complex.cos_add_sin_mul_I_zpow n (θ : ℂ)
  refine ⟨?_, ?_, hpow⟩
  · simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero] using
      (congrArg Complex.re hpow).symm
  · simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, zero_add, add_zero] using
      (congrArg Complex.im hpow).symm

/-- Theorem 4.7.7: For every real number x (with π from Definition 4.7.2),
cos (x + π) = -cos x and sin (x + π) = -sin x.
In particular, cos (x + 2π) = cos x and sin (x + 2π) = sin x,
so sin and cos are periodic with period 2π. -/
theorem real_sine_cosine_pi_antiperiodicity_and_two_pi_periodicity :
    (∀ x : ℝ,
      Real.cos (x + firstPositiveSineZero) = -Real.cos x ∧
      Real.sin (x + firstPositiveSineZero) = -Real.sin x) ∧
    (∀ x : ℝ,
      Real.cos (x + 2 * firstPositiveSineZero) = Real.cos x ∧
      Real.sin (x + 2 * firstPositiveSineZero) = Real.sin x) ∧
    Function.Periodic Real.cos (2 * firstPositiveSineZero) ∧
    Function.Periodic Real.sin (2 * firstPositiveSineZero) := by
  have hpi := helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · simpa [hpi] using (Real.cos_add_pi x)
    · simpa [hpi] using (Real.sin_add_pi x)
  · intro x
    constructor
    · simpa [hpi] using (Real.cos_add_two_pi x)
    · simpa [hpi] using (Real.sin_add_two_pi x)
  · simpa [hpi] using (Real.cos_periodic)
  · simpa [hpi] using (Real.sin_periodic)

/-- Helper for Theorem 4.7.8: `firstPositiveSineZero` is nonzero. -/
lemma helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero :
    firstPositiveSineZero ≠ 0 := by
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  simpa [hpi] using (Real.pi_ne_zero : Real.pi ≠ 0)

/-- Theorem 4.7.8: For every real number `x` (with `π` given by Definition 4.7.2),
`Real.sin x = 0` if and only if `x / π` is an integer. -/
theorem real_sine_eq_zero_iff_div_firstPositiveSineZero_integer (x : ℝ) :
    Real.sin x = 0 ↔ ∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) := by
  rw [helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, (div_eq_iff Real.pi_ne_zero).mpr hn.symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, ((div_eq_iff Real.pi_ne_zero).mp hn).symm⟩

end Section07
end Chap04
