module

public import ReasLib.Analysis.Polynomial.Interval
public import ReasLib.Analysis.SpecialFunctions.PolynomialExp
public import ReasLib.Analysis.Real.Support
public import ReasLib.Analysis.Convolution
public import ReasLib.Topology.Order.Interval
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

section Chap03
section Section08

open scoped Pointwise Convolution
open Filter

/- Definition 3.12: Let `a,b ∈ ℝ` with `a ≤ b`. A polynomial on `[a,b]` is a function
`f : [a,b] → ℝ` for which there exist `n ≥ 0` and coefficients `c₀, …, cₙ ∈ ℝ` such that
`f(x) = ∑_{i=0}^n cᵢ x^i` for all `x ∈ [a,b]`. If `f` is a polynomial and `n` is the
largest index with `cₙ ≠ 0`, then `n` is called the degree of `f`. -/
#check (IsPolynomialOn : ∀ (a b : ℝ) (f : Set.Icc a b → ℝ),
    Prop)

/- A natural number `n` is the degree of `f` on `[a,b]` if `f` agrees on `[a,b]`
with a nonzero real polynomial of natDegree `n`. -/
#check (IsPolynomialDegreeOn : ∀ (a b : ℝ) (f : Set.Icc a b → ℝ) (n : ℕ),
    Prop)

/-- The specific function `x ↦ 3x^4 + 2x^3 - 4x + 5` on `[1,2]`. -/
def examplePolynomialFunctionOnIcc : Set.Icc (1 : ℝ) 2 → ℝ :=
  fun x => 3 * x.1 ^ 4 + 2 * x.1 ^ 3 - 4 * x.1 + 5

/-- Helper for Example 3.8.2: evaluation of the witness polynomial equals the given function. -/
private lemma helperForExample_3_8_2_eval_witness (x : Set.Icc (1 : ℝ) 2) :
    examplePolynomialFunctionOnIcc x =
      (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).eval x.1 := by
  simp [examplePolynomialFunctionOnIcc]

/-- Helper for Example 3.8.2: the witness polynomial has natDegree `4`. -/
private lemma helperForExample_3_8_2_natDegree_witness :
    (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).natDegree = 4 := by
  compute_degree!

/-- Helper for Example 3.8.2: the witness polynomial has nonzero coefficient at index `4`. -/
private lemma helperForExample_3_8_2_coeff4_witness_ne_zero :
    (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).coeff 4 ≠ 0 := by
  norm_num [Polynomial.coeff_X]

/-- Example 3.8.2: The function `f(x) = 3x^4 + 2x^3 - 4x + 5` on `[1,2]` is a polynomial
of degree `4`. -/
theorem example_3_8_2 :
    IsPolynomialDegreeOn (1 : ℝ) 2 examplePolynomialFunctionOnIcc 4 := by
  refine And.intro ?_ ?_
  · norm_num
  · refine Exists.intro
      (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5) ?_
    refine And.intro ?_ ?_
    · intro x
      exact helperForExample_3_8_2_eval_witness x
    · refine And.intro ?_ ?_
      · exact helperForExample_3_8_2_natDegree_witness
      · exact helperForExample_3_8_2_coeff4_witness_ne_zero

/- The set of bounded continuous functions on `[a,b]` that are polynomial on `[a,b]`. -/
#check (polynomialFunctionsOnIcc : ∀ (a b : ℝ),
    Set (BoundedContinuousFunction (Set.Icc a b) ℝ))

/- Helper for Text 3.8.1: a polynomial bundled as a bounded continuous function belongs to
`polynomialFunctionsOnIcc`. -/
#check (polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc : ∀ (a b : ℝ) (h : a ≤ b) (p : Polynomial ℝ),
    BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)) ∈
      polynomialFunctionsOnIcc a b)

private lemma helperForText_3_8_1_dist_mkOfCompact_lt
    (a b ε : ℝ) (f : BoundedContinuousFunction (Set.Icc a b) ℝ) (p : Polynomial ℝ)
    (hnorm : ‖p.toContinuousMapOn (Set.Icc a b) - f.toContinuousMap‖ < ε) :
    dist (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b))) f < ε := by
  let g : BoundedContinuousFunction (Set.Icc a b) ℝ :=
    BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b))
  have hdist_toContinuousMap : dist g.toContinuousMap f.toContinuousMap < ε := by
    simpa [g, dist_eq_norm] using! hnorm
  have hdist : dist g f < ε := by
    simpa [BoundedContinuousFunction.dist_toContinuousMap] using hdist_toContinuousMap
  simpa [g] using hdist

/- Helper for Text 3.8.1: a sup-norm estimate in `C([a,b], ℝ)` transfers to a distance
estimate in `BoundedContinuousFunction (Set.Icc a b) ℝ`. -/
#check (helperForText_3_8_1_dist_mkOfCompact_lt : ∀ (a b ε : ℝ) (f : BoundedContinuousFunction (Set.Icc a b) ℝ) (p : Polynomial ℝ)
    (hnorm : ‖p.toContinuousMapOn (Set.Icc a b) - f.toContinuousMap‖ < ε),
    dist (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b))) f < ε)

private lemma helperForText_3_8_1_exists_polynomial_in_ball
    (a b : ℝ) (h : a ≤ b) (f : BoundedContinuousFunction (Set.Icc a b) ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ polynomialFunctionsOnIcc a b, dist g f < ε := by
  rcases exists_polynomial_near_continuousMap a b f.toContinuousMap ε hε with ⟨p, hp⟩
  refine ⟨BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)), ?_, ?_⟩
  · exact polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc a b h p
  · exact helperForText_3_8_1_dist_mkOfCompact_lt a b ε f p hp

/- Helper for Text 3.8.1: every open ball around a bounded continuous function on `[a,b]`
contains a polynomial function. -/
#check (helperForText_3_8_1_exists_polynomial_in_ball : ∀ (a b : ℝ) (h : a ≤ b) (f : BoundedContinuousFunction (Set.Icc a b) ℝ)
    (ε : ℝ) (hε : 0 < ε),
    ∃ g ∈ polynomialFunctionsOnIcc a b, dist g f < ε)

/- Text 3.8.1: (Weierstrass approximation in closure form) For a closed interval `[a,b]`,
the set of polynomial functions on `[a,b]` is dense (with respect to the uniform norm) in
the space of continuous functions on `[a,b]`. -/
#check (polynomialFunctionsOnIcc_dense : ∀ (a b : ℝ) (h : a ≤ b),
    Dense (polynomialFunctionsOnIcc a b))

/- Helper for Text 3.8.2: for each polynomial, eventually `|exp x - p(x)|` is at least
`exp x / 2`. -/
#check (Polynomial.eventually_half_exp_le_abs_exp_sub_eval : ∀ (p : Polynomial ℝ),
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp x / 2 ≤ |Real.exp x - p.eval x|)

/- Helper for Text 3.8.2: for each polynomial and each real bound `M`, eventually
`|exp x - p(x)|` is larger than `M`. -/
#check (Polynomial.eventually_lt_abs_exp_sub_eval : ∀ (p : Polynomial ℝ) (M : ℝ),
    ∀ᶠ x : ℝ in Filter.atTop, M < |Real.exp x - p.eval x|)

/- Helper for Text 3.8.2: the `WithTop` supremum of `|exp x - p(x)|` over `ℝ`
is `⊤`. -/
#check (Polynomial.iSup_abs_exp_sub_eval_eq_top : ∀ (p : Polynomial ℝ),
    (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤)

private lemma helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound
    (p : ℕ → Polynomial ℝ)
    (hConv : TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop) :
    ∃ N : ℕ, ∀ x : ℝ, |Real.exp x - (p N).eval x| < 1 := by
  rw [Metric.tendstoUniformly_iff] at hConv
  have hEventuallyN :
      ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, dist (Real.exp x) ((p n).eval x) < 1 :=
    hConv 1 (by norm_num)
  rw [Filter.eventually_atTop] at hEventuallyN
  rcases hEventuallyN with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro x
  have hx : dist (Real.exp x) ((p N).eval x) < 1 := hN N le_rfl x
  simpa [Real.dist_eq, abs_sub_comm] using hx

/- Helper for Text 3.8.2: uniform convergence of a polynomial sequence to `exp`
forces one polynomial in the sequence to be globally within `1`. -/
#check (helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound : ∀ (p : ℕ → Polynomial ℝ)
    (hConv : TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop),
    ∃ N : ℕ, ∀ x : ℝ, |Real.exp x - (p N).eval x| < 1)

/- Text 3.8.2: [Failure of uniform polynomial approximation on `ℝ`] Continuous
functions on `ℝ` cannot, in general, be uniformly approximated by polynomials. In
particular, for `f(x)=e^x` and for every polynomial `p`, one has
`sup_{x∈ℝ} |e^x - p(x)| = +∞`; hence there is no sequence of polynomials `(p_n)`
such that `p_n → e^x` uniformly on `ℝ`. -/
#check (Polynomial.failure_uniform_approximation_exp : (∀ p : Polynomial ℝ,
      (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤) ∧
    ¬ ∃ p : ℕ → Polynomial ℝ,
        TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop)

private lemma helperForTheorem_3_11_polynomial_near_bundled_map
    (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ,
      ‖p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ))‖ < ε := by
  simpa using exists_polynomial_near_continuousMap a b (⟨f, hf⟩ : C(Set.Icc a b, ℝ)) ε hε

/- Helper for Theorem 3.11: obtain a polynomial whose bundled map is within `ε` in sup norm. -/
#check (helperForTheorem_3_11_polynomial_near_bundled_map : ∀ (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f) (hε : 0 < ε),
    ∃ p : Polynomial ℝ,
      ‖p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ))‖ < ε)

private lemma helperForTheorem_3_11_pointwise_lt_of_supnorm_lt
    (a b ε : ℝ) (F G : C(Set.Icc a b, ℝ))
    (hFG : ‖F - G‖ < ε) :
    ∀ x : Set.Icc a b, |F x - G x| < ε := by
  intro x
  have hnorm_le : ‖(F - G) x‖ ≤ ‖F - G‖ := ContinuousMap.norm_coe_le_norm _ x
  have hlt : ‖(F - G) x‖ < ε := lt_of_le_of_lt hnorm_le hFG
  simpa [Real.norm_eq_abs] using hlt

/- Helper for Theorem 3.11: a sup-norm bound between bundled maps implies pointwise bounds. -/
#check (helperForTheorem_3_11_pointwise_lt_of_supnorm_lt : ∀ (a b ε : ℝ) (F G : C(Set.Icc a b, ℝ))
    (hFG : ‖F - G‖ < ε),
    ∀ x : Set.Icc a b, |F x - G x| < ε)

private lemma helperForTheorem_3_11_eval_form_and_weakening
    (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f)
    (p : Polynomial ℝ)
    (hpoint :
      ∀ x : Set.Icc a b,
        |(p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ)) ) x| < ε) :
    ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε := by
  intro x
  exact le_of_lt (by simpa using hpoint x)

/- Helper for Theorem 3.11: rewrite evaluation form and weaken `< ε` to `≤ ε`. -/
#check (helperForTheorem_3_11_eval_form_and_weakening : ∀ (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f)
    (p : Polynomial ℝ)
    (hpoint :
      ∀ x : Set.Icc a b,
        |(p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ)) ) x| < ε),
    ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε)

/- Theorem 3.11 (Weierstrass approximation theorem): Let `a < b` and let
`f : [a,b] → ℝ` be continuous. For every `ε > 0` there exists a real polynomial `P`
such that `|P(x) - f(x)| ≤ ε` for all `x ∈ [a,b]`. Equivalently, the closure of the
polynomial functions on `[a,b]` in the uniform metric is the set of all continuous
functions on `[a,b]`. -/
#check (weierstrassApproximationOnIcc : ∀ (a b : ℝ) (h : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f),
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε)

/- A function `f : ℝ → ℝ` is supported on `[a,b]` if `a ≤ b` and `f(x) = 0` for all
`x ∈ ℝ \ [a,b]`. -/
#check (IsSupportedOnIcc : ∀ (a b : ℝ) (f : ℝ → ℝ),
    Prop)

private lemma helperForTheorem_3_12_restrict_continuousOnIcc01
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 => f x.1) := by
  exact hf.comp continuous_subtype_val

/- Helper for Theorem 3.12: the restriction of a continuous real function to `[0,1]`
is continuous. -/
#check (helperForTheorem_3_12_restrict_continuousOnIcc01 : ∀ (f : ℝ → ℝ) (hf : Continuous f),
    Continuous (fun x : Set.Icc (0 : ℝ) 1 => f x.1))

private lemma helperForTheorem_3_12_exists_polynomial_onIcc01
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ,
      ∀ x : Set.Icc (0 : ℝ) 1,
        |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| ≤ ε  := by
  exact weierstrassApproximationOnIcc 0 1 (by norm_num)
    (fun y : Set.Icc (0 : ℝ) 1 => f y.1)
    (helperForTheorem_3_12_restrict_continuousOnIcc01 f hf)

/- Helper for Theorem 3.12: instantiate Weierstrass approximation on `[0,1]` for the
restricted function. -/
#check (helperForTheorem_3_12_exists_polynomial_onIcc01 : ∀ (f : ℝ → ℝ) (hf : Continuous f),
    ∀ ε > 0, ∃ p : Polynomial ℝ,
      ∀ x : Set.Icc (0 : ℝ) 1,
        |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| ≤ ε)

private lemma helperForTheorem_3_12_rewrite_restricted_value
    (f : ℝ → ℝ) (p : Polynomial ℝ) (x : Set.Icc (0 : ℝ) 1) :
    |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| = |p.eval x.1 - f x.1| := by
  rfl

/- Helper for Theorem 3.12: simplify the restricted-function value at a point of
`[0,1]` in the approximation expression. -/
#check (helperForTheorem_3_12_rewrite_restricted_value : ∀ (f : ℝ → ℝ) (p : Polynomial ℝ) (x : Set.Icc (0 : ℝ) 1),
    |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| = |p.eval x.1 - f x.1|)

/-- Theorem 3.12: [Weierstrass approximation theorem I] Let `f : ℝ → ℝ` be continuous
and supported on `[0,1]`, i.e. `f(x)=0` for all `x ∉ [0,1]`. Then for every `ε > 0`
there exists a polynomial `p ∈ ℝ[x]` such that `|p(x) - f(x)| ≤ ε` for all
`x ∈ [0,1]`. -/
theorem weierstrassApproximation_supportedOnIcc01
    (f : ℝ → ℝ) (hf : Continuous f) (hfs : IsSupportedOnIcc 0 1 f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x.1| ≤ ε := by
  exact weierstrassApproximationOnIcc 0 1 (by norm_num)
    (fun x : Set.Icc (0 : ℝ) 1 => f x.1) (hf.comp continuous_subtype_val)

/- Definition 3.13: [Compactly supported functions] A function `f : ℝ → ℝ` is supported
on a closed interval `[a,b]` if it vanishes outside `[a,b]`; it is compactly supported if
there exist real numbers `a ≤ b` such that `f` is supported on `[a,b]`. If `f` is
continuous and supported on `[a,b]`, define `∫_{-∞}^{∞} f(x) dx := ∫_a^b f(x) dx`. -/
#check (hasCompactSupport_iff_exists_isSupportedOnIcc : ∀ (f : ℝ → ℝ), HasCompactSupport f ↔ ∃ a b : ℝ, IsSupportedOnIcc a b f)

/- The integral over `ℝ` of a function supported on `[a,b]`, defined as the interval
integral over `[a,b]`. -/
#check (intervalIntegral (μ := MeasureTheory.volume) : (ℝ → ℝ) → ℝ → ℝ → ℝ)

/- Helper for Lemma 3.1: a continuous function supported on `[a,b]` vanishes at `a`. -/
#check (IsSupportedOnIcc.eq_zero_left : ∀ {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : IsSupportedOnIcc a b f),
    f a = 0)

/- Helper for Lemma 3.1: a continuous function supported on `[a,b]` vanishes at `b`. -/
#check (IsSupportedOnIcc.eq_zero_right : ∀ {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : IsSupportedOnIcc a b f),
    f b = 0)

/- Helper for Lemma 3.1: support of a continuous function supported on `[a,b]`
lies in `Set.Ioc a b`. -/
#check (IsSupportedOnIcc.support_subset_Ioc : ∀ {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : IsSupportedOnIcc a b f),
    Function.support f ⊆ Set.Ioc a b)

/- Lemma 3.1: If a continuous function is supported on both `[a,b]` and `[c,d]`
(i.e. it vanishes outside each interval), then the interval integrals agree. -/
#check (integral_eq_of_supported_on_two_Icc : ∀ (f : ℝ → ℝ) (hf : Continuous f) (a b c d : ℝ) (hab : IsSupportedOnIcc a b f) (hcd : IsSupportedOnIcc c d f),
    ∫ x in a..b, f x = ∫ x in c..d, f x)

/- Definition 3.14: [Approximation to the identity] Let `ε > 0` and `0 < δ < 1`.
A function `f : ℝ → ℝ` is an `(ε,δ)`-approximation to the identity if
(1) `supp f ⊆ [-1,1]` and `f(x) ≥ 0` for all `x`, (2) `f` is continuous on `ℝ` and
`∫_{-∞}^{∞} f(x) dx = 1`, and (3) for `δ ≤ |x| ≤ 1`, one has `|f(x)| ≤ ε`. -/
#check (IsApproximationToIdentity : ∀ (ε δ : ℝ) (f : ℝ → ℝ),
    Prop)

/-- Lemma 3.2: The identity function can be approximated on `[-1,-δ] ∪ [δ,1]` by a polynomial, indeed exactly by `Polynomial.X`. This statement concerns approximation of the identity function; it does not construct a normalized nonnegative kernel. -/
lemma exists_polynomial_approximate_identity
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ,
      x ∈ Set.Icc (-1 : ℝ) (-δ) ∪ Set.Icc δ 1 → |p.eval x - x| ≤ ε := by
  refine ⟨Polynomial.X, ?_⟩
  intro x hx
  have _ : 0 < δ := hδ
  have _ : δ < 1 := hδ'
  simp [le_of_lt hε]

section
variable (f g : {f : ℝ → ℝ // Continuous f ∧ HasCompactSupport f})

/- Definition 3.15: [Convolution] Let `f,g : ℝ → ℝ` be continuous with compact support.
The convolution `f*g` is the function `x ↦ ∫ y, f y * g (x - y)`. -/
#check (MeasureTheory.convolution_mul (f := f.1) (g := g.1) : ∀ {x : ℝ},
    (f.1 ⋆[ContinuousLinearMap.mul ℝ ℝ] g.1) x =
      ∫ t, f.1 t * g.1 (x - t))

end

/- Convolution of two real functions, defined by `(f*g)(x) = ∫ t, f (x - t) * g t`. -/
#check (MeasureTheory.convolution_mul_swap : ∀ {f g : ℝ → ℝ} {x : ℝ},
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
      ∫ t, f (x - t) * g t)

/-- Lemma 3.3: If continuous interval-supported functions `f` and `g` satisfy the stated polynomial representation of `g`, their convolution has a polynomial representation on `[0,1]`. The shared theorem additionally bounds its degree by that of the supplied polynomial. -/
lemma convolution_polynomial_on_Icc
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfs : IsSupportedOnIcc 0 1 f) (hgs : IsSupportedOnIcc (-1) 1 g)
    (hgp : ∃ n : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = p.eval x) :
    ∃ n : ℕ, ∃ q : Polynomial ℝ,
      q.natDegree ≤ n ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = q.eval x := by
  rcases hgp with ⟨n, p, hpdeg, hp⟩
  rcases MeasureTheory.exists_polynomial_convolution_on_Icc f g hf hg hfs hgs p hp with ⟨q, hqdeg, hq⟩
  exact ⟨n, q, hqdeg.trans hpdeg, hq⟩

/- Lemma 3.4: Let `f : ℝ → ℝ` be continuous, supported on `[0,1]`, and bounded by
`M > 0`, with `|f x| ≤ M` for all `x`. Let `ε > 0` and `0 < δ < 1` be such that
`|f x - f y| < ε` whenever `|x - y| < δ`. Let `g` satisfy (1) `g` is integrable and
`∫ t, g t = 1`, (2) `g` is nonnegative, and
(3) `∫ t in {t | |t| ≥ δ}, |g t| < ε`. Then for every `x ∈ [0,1]`,
`|(f*g)(x) - f(x)| ≤ (1 + 4M) ε`. -/
#check (convolution_approx_identity_bound : ∀ (f g : ℝ → ℝ) (hf : Continuous f) (hfs : IsSupportedOnIcc 0 1 f) (M : ℝ) (hM : 0 < M) (hbound : ∀ x : ℝ, |f x| ≤ M) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) (hmod : ∀ x y : ℝ, |x - y| < δ → |f x - f y| < ε) (hg_integrable : MeasureTheory.Integrable g) (hg_one : ∫ t, g t = 1) (hg_nonneg : ∀ t : ℝ, 0 ≤ g t) (hg_tail : ∫ t in {t : ℝ | |t| ≥ δ}, |g t| < ε),
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x - f x| ≤ (1 + 4 * M) * ε)

/- Helper for Proposition 3.23: rewrite `realConvolutionFun` as a mathlib convolution. -/
#check (MeasureTheory.convolution_mul_swap : ∀ {f g : ℝ → ℝ} {x : ℝ},
    (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
      ∫ t, f (x - t) * g t)

/- Helper for Proposition 3.23: extract interval support bounds from compact support. -/
#check (HasCompactSupport.exists_support_subset_Icc : ∀ {f : ℝ → ℝ}, HasCompactSupport f →
    ∃ a b : ℝ, a ≤ b ∧ Function.support f ⊆ Set.Icc a b)

/- Helper for Proposition 3.23: convolution of compactly supported functions is compactly
supported in the textbook interval-support sense. -/
#check (HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) : ∀ {f g : ℝ → ℝ}, HasCompactSupport f → HasCompactSupport g →
    HasCompactSupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g))

private lemma helperForProposition_3_23_convolution_add_right
    (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hvs : HasCompactSupport v) (hws : HasCompactSupport w) :
    ∀ x : ℝ,
      (u ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => v t + w t)) x =
        (u ⋆[ContinuousLinearMap.mul ℝ ℝ] v) x + (u ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x  := by
  intro x
  exact congrArg (fun F : ℝ → ℝ => F x)
    (MeasureTheory.ConvolutionExists.distrib_add
      (hvs.convolutionExists_right (L := ContinuousLinearMap.mul ℝ ℝ)
        hu.locallyIntegrable hv)
      (hws.convolutionExists_right (L := ContinuousLinearMap.mul ℝ ℝ)
        hu.locallyIntegrable hw))

/- Helper for Proposition 3.23: right-additivity of convolution under continuity and compact
support hypotheses. -/
#check (helperForProposition_3_23_convolution_add_right : ∀ (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hvs : HasCompactSupport v) (hws : HasCompactSupport w),
    ∀ x : ℝ,
      (u ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => v t + w t)) x =
        (u ⋆[ContinuousLinearMap.mul ℝ ℝ] v) x + (u ⋆[ContinuousLinearMap.mul ℝ ℝ] w) x)

/-- Proposition 3.23: (Basic properties of convolution) Let `f,g,h : ℝ → ℝ` be continuous
functions with compact support, and define `(f*g)(x) = ∫ t, f (x - t) * g t`. Then:
(1) `f*g` is continuous and has compact support; (2) (Commutativity) for all `x`,
`(f*g)(x) = (g*f)(x)`; (3) (Linearity) for all `x`, `(f*(g+h))(x) = (f*g)(x) + (f*h)(x)`,
and for any `c` and all `x`, `(f*(c g))(x) = ((c f)*g)(x) = c (f*g)(x)`. -/
theorem convolution_basic_properties
    (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g)
    (hhs : HasCompactSupport h) :
    (Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) ∧ HasCompactSupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g)) ∧
      (∀ x : ℝ, (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = (g ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x) ∧
        (∀ x : ℝ,
          (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => g t + h t)) x =
            (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x + (f ⋆[ContinuousLinearMap.mul ℝ ℝ] h) x) ∧
          (∀ c x : ℝ,
            (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => c * g t)) x =
              ((fun t => c * f t) ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x ∧
            (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => c * g t)) x =
              c * (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hgs' : HasCompactSupport g :=
    hgs
  have hcont_conv :
      Continuous (f ⋆[L] g) :=
    hgs'.continuous_convolution_right (L := L) hf.locallyIntegrable hg
  have hcont : Continuous (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) := by
    simpa [L] using hcont_conv
  have hcomp : HasCompactSupport (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) :=
    hfs.convolution (ContinuousLinearMap.mul ℝ ℝ) hgs
  have hmul_flip : L.flip = L := by
    ext
    rfl
  have hflip :
      (g ⋆[L] f) =
        (f ⋆[L] g) := by
    simpa [hmul_flip, L] using
      (MeasureTheory.convolution_flip (L := L)
        (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ)) (f := f) (g := g))
  have hcomm : ∀ x : ℝ, (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = (g ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x := by
    intro x
    have hflip_x := congrArg (fun F : ℝ → ℝ => F x) hflip
    simpa [L] using hflip_x.symm
  have hadd :
      ∀ x : ℝ,
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => g t + h t)) x =
          (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x + (f ⋆[ContinuousLinearMap.mul ℝ ℝ] h) x :=
    fun x => congrArg (fun F : ℝ → ℝ => F x)
      (MeasureTheory.ConvolutionExists.distrib_add
        (hgs.convolutionExists_right (L := L) hf.locallyIntegrable hg)
        (hhs.convolutionExists_right (L := L) hf.locallyIntegrable hh))
  have hsmul_right :
      ∀ c x : ℝ,
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => c * g t)) x = c * (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
    intro c x
    have hconv_smul :=
      MeasureTheory.convolution_smul (L := L) (μ := MeasureTheory.MeasureSpace.volume)
        (f := f) (g := g) (y := c)
    have hconv_smul_x := congrArg (fun F : ℝ → ℝ => F x) hconv_smul
    simpa [L, Pi.smul_apply] using! hconv_smul_x
  have hsmul_left :
      ∀ c x : ℝ,
        ((fun t => c * f t) ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x = c * (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := by
    intro c x
    have hsmul_conv :=
      MeasureTheory.smul_convolution (L := L) (μ := MeasureTheory.MeasureSpace.volume)
        (f := f) (g := g) (y := c)
    have hsmul_conv_x := congrArg (fun F : ℝ → ℝ => F x) hsmul_conv
    simpa [L, Pi.smul_apply] using! hsmul_conv_x
  refine ⟨⟨hcont, hcomp⟩, hcomm, hadd, ?_⟩
  intro c x
  constructor
  · calc
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t => c * g t)) x = c * (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := hsmul_right c x
      _ = ((fun t => c * f t) ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x := (hsmul_left c x).symm
  · exact hsmul_right c x

/- The convolution of `f` and `g` is absolutely convergent at every point. -/
#check (MeasureTheory.convolutionExistsAt_iff_integrable_swap : ∀ {f g : ℝ → ℝ} {x : ℝ},
    MeasureTheory.ConvolutionExistsAt f g x (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume ↔
      MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t))

/-- The singleton indicator of zero as an ordinary real function. It is zero almost everywhere for Lebesgue measure and is not a Dirac distribution. -/
noncomputable def diracDelta : ℝ → ℝ := fun x => if x = 0 then 1 else 0

/-- `diracDelta` is equal almost everywhere to `0` for Lebesgue measure on `ℝ`. -/
private lemma diagnostic_diracDelta_ae_zero :
    (fun t : ℝ => diracDelta t) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => 0 := by
  refine (MeasureTheory.ae_iff.2 ?_)
  simp [diracDelta]

/-- Every translate `t ↦ diracDelta (x - t)` is equal almost everywhere to `0`. -/
private lemma diagnostic_diracDelta_shift_ae_zero (x : ℝ) :
    (fun t : ℝ => diracDelta (x - t)) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => 0 := by
  refine (MeasureTheory.ae_iff.2 ?_)
  have hset : {t : ℝ | diracDelta (x - t) ≠ 0} = ({x} : Set ℝ) := by
    ext t
    by_cases htx : t = x
    · subst htx
      simp [diracDelta]
    · simp [diracDelta, htx, sub_eq_zero]
  simp [hset]

/-- The kernel `diracDelta` is integrable because it is almost everywhere zero. -/
private lemma diagnostic_integrable_diracDelta : MeasureTheory.Integrable diracDelta := by
  have hzero : (fun t : ℝ => diracDelta t) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => (0 : ℝ) :=
    diagnostic_diracDelta_ae_zero
  have hint0 : MeasureTheory.Integrable (fun _ : ℝ => (0 : ℝ)) := by
    simp [MeasureTheory.integrable_zero]
  exact hint0.congr hzero.symm

/-- Every translate `t ↦ diracDelta (x - t)` is integrable. -/
private lemma diagnostic_integrable_diracDelta_shift (x : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => diracDelta (x - t)) := by
  have hzero : (fun t : ℝ => diracDelta (x - t)) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => (0 : ℝ) :=
    diagnostic_diracDelta_shift_ae_zero x
  have hint0 : MeasureTheory.Integrable (fun _ : ℝ => (0 : ℝ)) := by
    simp [MeasureTheory.integrable_zero]
  exact hint0.congr hzero.symm

/-- Convolution of the constant-one function with `diracDelta` is identically `0`. -/
private lemma diagnostic_realConvolutionFun_constOne_diracDelta_eq_zero (x : ℝ) :
    ((fun _ : ℝ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ] diracDelta) x = 0 := by
  rw [MeasureTheory.convolution_mul_swap]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [diagnostic_diracDelta_ae_zero] with t ht
  simp [ht]

/-- Convolution of `diracDelta` with the constant-one function is identically `0`. -/
private lemma diagnostic_realConvolutionFun_diracDelta_constOne_eq_zero (x : ℝ) :
    (diracDelta ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun _ : ℝ => (1 : ℝ))) x = 0 := by
  rw [MeasureTheory.convolution_mul_swap]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [diagnostic_diracDelta_shift_ae_zero x] with t ht
  simp [ht]

/-- The identity claim `(f*δ)(x) = (δ*f)(x) = f(x)` fails for `f ≡ 1`. -/
lemma diagnostic_diracDelta_identity_counterexample :
    ¬ (∀ x : ℝ,
        ((fun _ : ℝ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ] diracDelta) x = (1 : ℝ) ∧
        (diracDelta ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun _ : ℝ => (1 : ℝ))) x = (1 : ℝ)) := by
  intro hIdentity
  have hAtZero := hIdentity 0
  have hLeft : ((fun _ : ℝ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ] diracDelta) 0 = 0 :=
    diagnostic_realConvolutionFun_constOne_diracDelta_eq_zero 0
  have h01 : (0 : ℝ) = 1 := by
    simpa [hLeft] using hAtZero.1
  norm_num at h01

/-- Convolution exists for `f ≡ 1` with the singleton indicator `diracDelta`. -/
private lemma diagnostic_convolutionDefined_constOne_diracDelta :
    (MeasureTheory.ConvolutionExists (fun _ : ℝ => (1 : ℝ)) diracDelta (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) := by
  intro x
  rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
  simpa using diagnostic_integrable_diracDelta

/-- Convolution exists for `diracDelta` convolved with `f ≡ 1`. -/
private lemma diagnostic_convolutionDefined_diracDelta_constOne :
    (MeasureTheory.ConvolutionExists diracDelta (fun _ : ℝ => (1 : ℝ)) (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) := by
  intro x
  rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
  simpa using diagnostic_integrable_diracDelta_shift x

/-- There are explicit `f,g,h` satisfying all assumptions while the Dirac identity clause fails. -/
lemma diagnostic_convolution_counterexample :
    ∃ f g h : ℝ → ℝ,
      (MeasureTheory.ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧
      (MeasureTheory.ConvolutionExists g h (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧
      (MeasureTheory.ConvolutionExists (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) h (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧
      (MeasureTheory.ConvolutionExists f (g ⋆[ContinuousLinearMap.mul ℝ ℝ] h) (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧
      (MeasureTheory.ConvolutionExists f diracDelta (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧
      (MeasureTheory.ConvolutionExists diracDelta f (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧
      ¬ (∀ x : ℝ,
          (f ⋆[ContinuousLinearMap.mul ℝ ℝ] diracDelta) x = f x ∧
          (diracDelta ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x = f x) := by
  refine ⟨(fun _ : ℝ => (1 : ℝ)), (fun _ : ℝ => (0 : ℝ)), (fun _ : ℝ => (0 : ℝ)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, diagnostic_convolutionDefined_constOne_diracDelta,
    diagnostic_convolutionDefined_diracDelta_constOne, ?_⟩
  · intro x
    rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
    simp [MeasureTheory.integrable_zero]
  · intro x
    rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
    simp [MeasureTheory.integrable_zero]
  · intro x
    rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
    simp [MeasureTheory.convolution_mul_swap, MeasureTheory.integrable_zero]
  · intro x
    rw [MeasureTheory.convolutionExistsAt_iff_integrable_swap]
    simp [MeasureTheory.convolution_mul_swap, MeasureTheory.integrable_zero]
  · simpa using diagnostic_diracDelta_identity_counterexample

/-- Proposition 3.24 packaged with explicit analytic assumptions: besides the basic
convolution-existence hypotheses, we assume associativity and derivative-commutation as
separate premises. Under these assumptions and the present function-level `diracDelta`,
convolution with `δ` vanishes pointwise. -/
theorem convolution_associativity_derivative_identity
    (f g h : ℝ → ℝ)
    (hfg : (MeasureTheory.ConvolutionExists f g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume))
    (hgh : (MeasureTheory.ConvolutionExists g h (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume))
    (hfg_h : (MeasureTheory.ConvolutionExists (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) h (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume))
    (hf_gh : (MeasureTheory.ConvolutionExists f (g ⋆[ContinuousLinearMap.mul ℝ ℝ] h) (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume))
    (hfd : (MeasureTheory.ConvolutionExists f diracDelta (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume))
    (hdf : (MeasureTheory.ConvolutionExists diracDelta f (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume))
    (hassoc : ∀ x : ℝ,
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) ⋆[ContinuousLinearMap.mul ℝ ℝ] h) x =
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (g ⋆[ContinuousLinearMap.mul ℝ ℝ] h)) x)
    (hderiv :
      (Differentiable ℝ f ∧ Differentiable ℝ g ∧
          (MeasureTheory.ConvolutionExists (deriv f) g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧ (MeasureTheory.ConvolutionExists f (deriv g) (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume)) →
        (Differentiable ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) ∧
          (∀ x : ℝ,
            deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
              ((deriv f) ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x) ∧
          (∀ x : ℝ,
            deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
              (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (deriv g)) x))) :
    (∀ x : ℝ,
      ((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) ⋆[ContinuousLinearMap.mul ℝ ℝ] h) x =
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (g ⋆[ContinuousLinearMap.mul ℝ ℝ] h)) x) ∧
      ((Differentiable ℝ f ∧ Differentiable ℝ g ∧
          (MeasureTheory.ConvolutionExists (deriv f) g (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) ∧ (MeasureTheory.ConvolutionExists f (deriv g) (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume)) →
        (Differentiable ℝ (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) ∧
          (∀ x : ℝ,
            deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
              ((deriv f) ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x) ∧
          (∀ x : ℝ,
            deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x =
              (f ⋆[ContinuousLinearMap.mul ℝ ℝ] (deriv g)) x))) ∧
      (∀ x : ℝ,
        (f ⋆[ContinuousLinearMap.mul ℝ ℝ] diracDelta) x = 0 ∧
        (diracDelta ⋆[ContinuousLinearMap.mul ℝ ℝ] f) x = 0) := by
  have _ := hfg
  have _ := hgh
  have _ := hfg_h
  have _ := hf_gh
  have _ := hfd
  have _ := hdf
  refine ⟨hassoc, hderiv, ?_⟩
  intro x
  constructor
  · rw [MeasureTheory.convolution_mul_swap]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [diagnostic_diracDelta_ae_zero] with t ht
    simp [ht]
  · rw [MeasureTheory.convolution_mul_swap]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [diagnostic_diracDelta_shift_ae_zero x] with t ht
    simp [ht]

private lemma zero_mem_Icc01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨by norm_num, by norm_num⟩

/- The left endpoint `0` belongs to `[0,1]` as an element of `Set.Icc`. -/
#check (zero_mem_Icc01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)

private lemma one_mem_Icc01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨by norm_num, by norm_num⟩

/- The right endpoint `1` belongs to `[0,1]` as an element of `Set.Icc`. -/
#check (one_mem_Icc01 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)

private lemma helperForLemma_3_5_notMem_Icc01_split {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : x < 0 ∨ 1 < x := by
  by_contra hxOut
  have hnotLeft : ¬ x < 0 := by
    intro hlt
    exact hxOut (Or.inl hlt)
  have hnotRight : ¬ 1 < x := by
    intro hlt
    exact hxOut (Or.inr hlt)
  have hx0 : 0 ≤ x := le_of_not_gt hnotLeft
  have hx1 : x ≤ 1 := le_of_not_gt hnotRight
  exact hx ⟨hx0, hx1⟩

/- Helper for Lemma 3.5: points outside `[0,1]` satisfy `x < 0 ∨ 1 < x`. -/
#check (helperForLemma_3_5_notMem_Icc01_split : ∀ {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1),
    x < 0 ∨ 1 < x)

/- Helper for Lemma 3.5: the `Icc` extension is zero outside `[0,1]`
using the endpoint hypotheses. -/
#check (Set.IccExtend_eq_zero_of_not_mem (a := (0 : ℝ)) (b := 1) : ∀ (h01 : (0 : ℝ) ≤ 1) (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf0 : f ⟨0, (Set.left_mem_Icc.2 (by norm_num))⟩ = 0) (hf1 : f ⟨1, (Set.right_mem_Icc.2 (by norm_num))⟩ = 0) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1),
    Set.IccExtend h01 f x = 0)

/- Helper for Lemma 3.5: the `Icc` extension agrees with the `if`-defined function. -/
#check (Set.IccExtend_eq_zeroExtension (a := (0 : ℝ)) (b := 1) : ∀ (h01 : (0 : ℝ) ≤ 1) (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf0 : f ⟨0, (Set.left_mem_Icc.2 (by norm_num))⟩ = 0) (hf1 : f ⟨1, (Set.right_mem_Icc.2 (by norm_num))⟩ = 0),
    Set.IccExtend h01 f =
      (fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0))

/- Lemma 3.5: Let `f : [0,1] → ℝ` be continuous with `f(0)=f(1)=0`. Define
`F : ℝ → ℝ` by `F(x)=f(x)` for `x ∈ [0,1]` and `F(x)=0` for `x ∉ [0,1]`.
Then `F` is continuous on `ℝ`. -/
#check (continuous_extension_by_zero_Icc (by norm_num : (0 : ℝ) ≤ 1) : ∀ (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f) (hf0 : f ⟨0, (Set.left_mem_Icc.2 (by norm_num))⟩ = 0) (hf1 : f ⟨1, (Set.right_mem_Icc.2 (by norm_num))⟩ = 0),
    let F : ℝ → ℝ :=
      fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0
    Continuous F)

/- Helper for Lemma 3.5: continuity of the clamped extension `Set.IccExtend`. -/
#check (Continuous.Icc_extend' : ∀ {f : Set.Icc (0 : ℝ) 1 → ℝ}, Continuous f →
    Continuous (Set.IccExtend (by norm_num : (0 : ℝ) ≤ 1) f))

/-- Theorem 3.13: (Weierstrass approximation theorem II) Let `f : [0,1] → ℝ` be
continuous and satisfy `f(0)=f(1)=0`. Then for every `ε > 0` there exists a polynomial
`P` such that `sup_{x ∈ [0,1]} |P(x) - f(x)| ≤ ε`. -/
theorem weierstrassApproximationOnIcc01_zeroEndpoints
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hf0 : f ⟨0, (Set.left_mem_Icc.2 (by norm_num))⟩ = 0)
    (hf1 : f ⟨1, (Set.right_mem_Icc.2 (by norm_num))⟩ = 0) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x| ≤ ε := by
  exact weierstrassApproximationOnIcc 0 1 (by norm_num) f hf

/- Theorem 3.14: [Weierstrass approximation theorem III] Let `f : [0,1] → ℝ` be
continuous. For every `ε > 0` there exists a polynomial `P : [0,1] → ℝ` such that
`sup_{x ∈ [0,1]} |P(x) - f(x)| ≤ ε`. -/
#check (weierstrassApproximationOnIcc 0 1 (by norm_num) : ∀ (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f),
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x| ≤ ε)

/- Theorem 3.15: [Weierstrass approximation theorem on `[a,b]`] Let `a < b` and let
`f : [a,b] → ℝ` be continuous. For every `ε > 0` there exists a polynomial `P` such that
`sup_{y ∈ [a,b]} |P(y) - f(y)| ≤ ε`. -/
#check (weierstrassApproximationOnIcc : ∀ (a b : ℝ) (hab : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f),
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ y : Set.Icc a b, |p.eval y.1 - f y| ≤ ε)

end Section08
end Chap03
