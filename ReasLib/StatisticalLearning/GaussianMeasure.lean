/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import ReasLib.Analysis.Real.FiniteSum
import ReasLib.MeasureTheory.Measure.FinsetSup
import ReasLib.Probability.Concentration.Chernoff
import ReasLib.Probability.Concentration.ExpectedMaximum
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Gaussian Measure Properties for Product Spaces

This file establishes properties of the standard Gaussian product measure and concentration
inequalities for linear functions of Gaussian random vectors.

## Main Definitions

* `stdGaussianPi` - Product measure of n i.i.d. standard Gaussians N(0,1)
* `stdGaussianE` - Pushforward of the product measure to Euclidean space

## Main Results

* `stdGaussianPi_isProbabilityMeasure` - Product Gaussian is a probability measure
* `stdGaussianE_eq_stdGaussian` - The Euclidean pushforward is the standard Gaussian
* `linear_cgf_bound_stdGaussianPi` - CGF bound for linear functions of Gaussians
* `linear_tail_bound_stdGaussianPi` - Tail bound: P[⟨a,w⟩ ≥ t] ≤ exp(-t²/(2‖a‖²))
* `linear_two_sided_tail_bound_stdGaussianPi` - Two-sided tail bound
* `integral_linear_stdGaussianPi_eq_zero` - Expectation of linear combination is 0

-/

open MeasureTheory ProbabilityTheory Real Finset BigOperators

namespace GaussianMeasure

/-- The standard 1D Gaussian measure has IsOpenPosMeasure: it assigns positive mass
    to all nonempty open sets. This follows from `volume ≪ gaussianReal 0 1`
    (via `gaussianReal_absolutelyContinuous'`) and the fact that Lebesgue measure on ℝ
    is IsOpenPosMeasure. -/
instance gaussianReal_zero_one_isOpenPosMeasure : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

/-- A centered real Gaussian measure of any variance is invariant under negation. -/
instance gaussianReal_zero_isNegInvariant (v : NNReal) :
    (gaussianReal (0 : ℝ) v).IsNegInvariant where
  neg_eq_self := by
    rw [Measure.neg_def, gaussianReal_map_neg, neg_zero]

variable {n : ℕ}

/-- Standard Gaussian product measure: the product of n independent standard Gaussians N(0,1) -/
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

/-! ## Gaussian Measure Properties -/

/-- `stdGaussianPi` is a probability measure. -/
instance stdGaussianPi_isProbabilityMeasure : IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi
  infer_instance

/-- A vector of independent standard Gaussian coordinates has the same law as its negation. -/
lemma stdGaussianPi_neg_symm (n : ℕ) :
    (stdGaussianPi n).map (fun w => -w) = stdGaussianPi n := by
  unfold stdGaussianPi
  exact Measure.map_neg_eq_self _

/-! ## Standard Gaussian on EuclideanSpace -/

/-- The standard Gaussian on Euclidean space, obtained from `stdGaussianPi n` by mapping the
coordinate vector through the inverse of `EuclideanSpace.equiv`. -/
noncomputable def stdGaussianE (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.map (EuclideanSpace.equiv (Fin n) ℝ).symm (stdGaussianPi n)

/-- The pushforward of the independent standard Gaussian coordinates to Euclidean space
equals the standard Gaussian measure on that space. -/
theorem stdGaussianE_eq_stdGaussian :
    stdGaussianE n = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  change (stdGaussianPi n).map (WithLp.toLp 2) = _
  exact ProbabilityTheory.map_pi_eq_stdGaussian

/-- `stdGaussianE` is a probability measure. -/
instance stdGaussianE_isProbabilityMeasure : IsProbabilityMeasure (stdGaussianE n) := by
  unfold stdGaussianE
  apply MeasureTheory.Measure.isProbabilityMeasure_map
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.aemeasurable

/-- The integral of any real-valued `f` over `stdGaussianE n` equals the integral over
`stdGaussianPi n` of `f` composed with the inverse Euclidean equivalence. -/
lemma integral_stdGaussianE_eq (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, f x ∂(stdGaussianE n) = ∫ w, f ((EuclideanSpace.equiv (Fin n) ℝ).symm w) ∂(stdGaussianPi n) := by
  unfold stdGaussianE
  exact integral_map_equiv (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv f

/-! ## Independence and MGF Properties

The key insight is that coordinate projections from `stdGaussianPi n` are independent
standard Gaussians. -/

/-- The coordinate projections from stdGaussianPi are independent -/
lemma iIndepFun_eval_stdGaussianPi :
    iIndepFun (fun i (w : Fin n → ℝ) => w i) (stdGaussianPi n) := by
  unfold stdGaussianPi
  exact iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-- The pushforward of stdGaussianPi under coordinate projection is gaussianReal 0 1 -/
lemma map_eval_stdGaussianPi (i : Fin n) :
    (stdGaussianPi n).map (fun w => w i) = gaussianReal 0 1 := by
  unfold stdGaussianPi
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq

/-- The moment-generating function of coordinate `i` at tilt `t` is `exp (t^2 / 2)`. -/
lemma mgf_eval_stdGaussianPi (i : Fin n) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = exp (t^2 / 2) := by
  have h_map : (stdGaussianPi n).map (fun w => w i) = gaussianReal 0 1 := map_eval_stdGaussianPi i
  rw [mgf_gaussianReal h_map t]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]

/-- CGF of coordinate projection equals t²/2 -/
lemma cgf_eval_stdGaussianPi (i : Fin n) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = t^2 / 2 := by
  unfold cgf
  rw [mgf_eval_stdGaussianPi i t]
  exact Real.log_exp (t^2 / 2)

/-- Integrability of exp(t * w_i) under stdGaussianPi -/
lemma integrable_exp_mul_eval_stdGaussianPi (i : Fin n) (t : ℝ) :
    Integrable (fun w : Fin n → ℝ => exp (t * w i)) (stdGaussianPi n) := by
  -- Use mgf_pos_iff: 0 < mgf X μ t ↔ Integrable (fun ω => exp (t * X ω)) μ
  -- Since mgf = exp(t²/2) > 0, we have integrability
  have h_mgf : mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t = exp (t^2 / 2) :=
    mgf_eval_stdGaussianPi i t
  have h_pos : 0 < mgf (fun w : Fin n → ℝ => w i) (stdGaussianPi n) t := by
    rw [h_mgf]; exact exp_pos _
  exact mgf_pos_iff.mp h_pos

/-! ## Scaled Coordinates

For scaled coordinates a * w_i, we compute MGF directly. -/

/-- The moment-generating function of the scaled coordinate `a * w i` at tilt `t`
is `exp ((t * a)^2 / 2)`. -/
lemma mgf_mul_eval_stdGaussianPi (a : ℝ) (i : Fin n) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => a * w i) (stdGaussianPi n) t = exp ((t * a)^2 / 2) := by
  -- mgf of (a * w_i) at t equals E[exp(t * a * w_i)] = mgf of w_i at (t * a)
  unfold mgf
  have h_eq : (fun w : Fin n → ℝ => exp (t * (a * w i))) =
      (fun w => exp ((t * a) * w i)) := by ext w; ring_nf
  rw [h_eq]
  -- Now use that E[exp((t*a) * w_i)] = exp((t*a)² / 2)
  have h_mgf := mgf_eval_stdGaussianPi i (t * a)
  unfold mgf at h_mgf
  rw [h_mgf]

/-- The cumulant-generating function of the scaled coordinate `a * w i` at tilt `t`
is `(t * a)^2 / 2`. -/
lemma cgf_mul_eval_stdGaussianPi (a : ℝ) (i : Fin n) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => a * w i) (stdGaussianPi n) t = (t * a)^2 / 2 := by
  unfold cgf
  rw [mgf_mul_eval_stdGaussianPi a i t]
  exact Real.log_exp ((t * a)^2 / 2)

/-- Independence of scaled coordinates -/
lemma iIndepFun_mul_eval_stdGaussianPi (a : Fin n → ℝ) :
    iIndepFun (fun i (w : Fin n → ℝ) => a i * w i) (stdGaussianPi n) := by
  apply iIndepFun.comp iIndepFun_eval_stdGaussianPi
  intro i
  exact measurable_const_mul (a i)

/-- Integrability of exp(t * (a * w_i)) under stdGaussianPi -/
lemma integrable_exp_mul_mul_eval_stdGaussianPi (a : ℝ) (i : Fin n) (t : ℝ) :
    Integrable (fun w : Fin n → ℝ => exp (t * (a * w i))) (stdGaussianPi n) := by
  have h_eq : (fun w : Fin n → ℝ => exp (t * (a * w i))) =
      (fun w => exp ((t * a) * w i)) := by ext w; ring_nf
  rw [h_eq]
  exact integrable_exp_mul_eval_stdGaussianPi i (t * a)

/-! ## CGF of Linear Sum -/

/-- Under `stdGaussianPi n`, the cumulant-generating function of `∑ i, a i * w i` at tilt `t`
is the sum of the coordinate contributions `(t * a i)^2 / 2`. -/
lemma cgf_linear_sum_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      ∑ i : Fin n, (t * a i)^2 / 2 := by
  -- Rewrite as sum of independent random variables
  have h_eq : (fun w : Fin n → ℝ => ∑ i, a i * w i) =
      (∑ i : Fin n, fun w => a i * w i) := by
    ext w
    simp only [Finset.sum_apply]
  rw [h_eq]
  -- Apply iIndepFun.cgf_sum
  have h_indep := iIndepFun_mul_eval_stdGaussianPi a
  have h_meas : ∀ i : Fin n, Measurable (fun w : Fin n → ℝ => a i * w i) :=
    fun i => (measurable_pi_apply (X := fun _ => ℝ) i).const_mul (a i)
  have h_int : ∀ i ∈ Finset.univ, Integrable (fun w => exp (t * (a i * w i))) (stdGaussianPi n) :=
    fun i _ => integrable_exp_mul_mul_eval_stdGaussianPi (a i) i t
  rw [h_indep.cgf_sum h_meas h_int]
  -- Now sum the individual CGFs
  apply Finset.sum_congr rfl
  intro i _
  exact cgf_mul_eval_stdGaussianPi (a i) i t

/-- Under `stdGaussianPi n`, the cumulant-generating function of `∑ i, a i * w i` at tilt `t`
is `t^2 / 2` times the sum of the squared coefficients. -/
lemma cgf_linear_sum_stdGaussianPi' (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      t^2 * (∑ i : Fin n, (a i)^2) / 2 := by
  rw [cgf_linear_sum_stdGaussianPi]
  -- Transform ∑ i, (t * a i)^2 / 2 to (∑ i, (t * a i)^2) / 2 to t^2 * (∑ i, (a i)^2) / 2
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-! ## CGF Bound -/

/-- The linear form with coefficients `a` has a quadratic cumulant-generating function bound
under `stdGaussianPi n`, with sub-Gaussian scale `Real.sqrt (∑ i, (a i)^2)`. -/
lemma linear_cgf_bound_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    cgf (fun w => ∑ i, a i * w i) (stdGaussianPi n) t ≤
      t^2 * (Real.sqrt (∑ i, (a i)^2))^2 / 2 := by
  rw [cgf_linear_sum_stdGaussianPi']
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-! ## Integrability -/

/-- Under `stdGaussianPi n`, the exponential of the linear form with coefficients `a`
is integrable at every real tilt `t`. -/
lemma integrable_exp_mul_linear_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    Integrable (fun w => exp (t * ∑ i, a i * w i)) (stdGaussianPi n) := by
  -- Use the independence-based integrability theorem
  have h := (iIndepFun_mul_eval_stdGaussianPi a).integrable_exp_mul_sum
    (fun i => (measurable_pi_apply (X := fun _ => ℝ) i).const_mul (a i))
    (s := Finset.univ)
    (fun i _ => integrable_exp_mul_mul_eval_stdGaussianPi (a i) i t)
  -- The goal and h differ only by how the sum is written
  refine h.congr ?_
  filter_upwards with w
  simp only [Finset.sum_apply]

/-- Under the standard Gaussian product measure `stdGaussianPi n`, the moment-generating
function of the linear sum `∑ i, a i * w i` at real tilt `t` is
`exp (t^2 * (∑ i, (a i)^2) / 2)`. -/
lemma mgf_linear_sum_stdGaussianPi (a : Fin n → ℝ) (t : ℝ) :
    mgf (fun w : Fin n → ℝ => ∑ i, a i * w i) (stdGaussianPi n) t =
      exp (t^2 * (∑ i, (a i)^2) / 2) := by
  rw [← ProbabilityTheory.exp_cgf (integrable_exp_mul_linear_stdGaussianPi a t),
    cgf_linear_sum_stdGaussianPi']

/-! ## Tail Bounds -/

/-- For a positive threshold `u` and positive sum of coefficient squares, the probability that
`∑ i, a i * w i` is at least `u` under `stdGaussianPi n` is at most
`exp (-u^2 / (2 * ∑ i, (a i)^2))`. -/
theorem linear_tail_bound_stdGaussianPi (a : Fin n → ℝ) (u : ℝ) (hu : 0 < u)
    (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n {w | u ≤ ∑ i, a i * w i}).toReal ≤
      exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
  -- Use chernoff_bound_subGaussian with σ = √(Σ aᵢ²)
  have hσ : 0 < Real.sqrt (∑ i, (a i)^2) := Real.sqrt_pos.mpr ha
  have h_cgf : ∀ t, cgf (fun w => ∑ i, a i * w i) (stdGaussianPi n) t ≤
      t^2 * (Real.sqrt (∑ i, (a i)^2))^2 / 2 := linear_cgf_bound_stdGaussianPi a
  have h_int : ∀ t, Integrable (fun w => exp (t * ∑ i, a i * w i)) (stdGaussianPi n) :=
    integrable_exp_mul_linear_stdGaussianPi a
  have h_bound := chernoff_bound_subGaussian hσ hu h_cgf h_int
  -- Simplify: √(Σaᵢ²)² = Σaᵢ²
  simp only [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h_bound
  exact h_bound

/-- For a positive threshold `u` and positive sum of coefficient squares, the probability that
`|∑ i, a i * w i|` is at least `u` under `stdGaussianPi n` is at most
`2 * exp (-u^2 / (2 * ∑ i, (a i)^2))`. -/
theorem linear_two_sided_tail_bound_stdGaussianPi (a : Fin n → ℝ) (u : ℝ)
    (hu : 0 < u) (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n {w | u ≤ |∑ i, a i * w i|}).toReal ≤
      2 * exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
  -- The two-sided bound follows from union bound on positive and negative tails
  -- Note: u ≤ |x| ↔ (u ≤ x ∨ u ≤ -x) when u > 0
  have h_union : {w : Fin n → ℝ | u ≤ |∑ i, a i * w i|} ⊆
      {w | u ≤ ∑ i, a i * w i} ∪ {w | u ≤ -(∑ i, a i * w i)} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases le_or_gt 0 (∑ i, a i * w i) with h | h
    · left
      rwa [abs_of_nonneg h] at hw
    · right
      rwa [abs_of_neg h] at hw
  -- Bound by sum of two one-sided bounds
  calc (stdGaussianPi n {w | u ≤ |∑ i, a i * w i|}).toReal
      ≤ (stdGaussianPi n ({w | u ≤ ∑ i, a i * w i} ∪ {w | u ≤ -(∑ i, a i * w i)})).toReal := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono h_union
    _ ≤ (stdGaussianPi n {w | u ≤ ∑ i, a i * w i}).toReal +
        (stdGaussianPi n {w | u ≤ -(∑ i, a i * w i)}).toReal := by
        rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        apply ENNReal.toReal_mono
        · exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
        · exact measure_union_le _ _
    _ ≤ exp (-u^2 / (2 * ∑ i, (a i)^2)) + exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
          apply add_le_add
          · exact linear_tail_bound_stdGaussianPi a u hu ha
          · -- For the negative, use symmetry: -⟨a,w⟩ = ⟨-a,w⟩
            have ha' : ∑ i, (-a i)^2 = ∑ i, (a i)^2 := by simp
            have h_bound := linear_tail_bound_stdGaussianPi (fun i => -a i) u hu (ha' ▸ ha)
            have hset :
                {w : Fin n → ℝ | u ≤ -(∑ i, a i * w i)} =
                  {w : Fin n → ℝ | u ≤ ∑ i, (-a i) * w i} := by
              ext w
              simp [Finset.sum_neg_distrib]
            rw [hset]
            simpa [ha'] using h_bound
    _ = 2 * exp (-u^2 / (2 * ∑ i, (a i)^2)) := by ring

/-! ## Expectation and Centering -/

/-- Integrability of coordinate projections over stdGaussianPi -/
lemma integrable_eval_stdGaussianPi (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) := by
  have hmeas : AEMeasurable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) :=
    (measurable_pi_apply i).aemeasurable
  rw [show (fun w : Fin n → ℝ => w i) = id ∘ (fun w => w i) from rfl]
  have hg : AEStronglyMeasurable id ((stdGaussianPi n).map (fun w => w i)) := by
    rw [map_eval_stdGaussianPi i]
    exact measurable_id.aestronglyMeasurable
  rw [← integrable_map_measure hg hmeas, map_eval_stdGaussianPi i]
  exact IsGaussian.integrable_id

/-- The absolute value of coordinate `i` is integrable under `stdGaussianPi n`. -/
lemma integrable_abs_eval_stdGaussianPi (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => |w i|) (stdGaussianPi n) :=
  (integrable_eval_stdGaussianPi i).abs

/-- The exponential `exp (t * |w i|)` is integrable under `stdGaussianPi n`
for every real tilt `t`. The exponentials at tilts `t` and `-t` together dominate it. -/
lemma integrable_exp_mul_abs_eval_stdGaussianPi (t : ℝ) (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => exp (t * |w i|)) (stdGaussianPi n) :=
  ProbabilityTheory.integrable_exp_mul_abs (integrable_exp_mul_eval_stdGaussianPi i t)
    (integrable_exp_mul_eval_stdGaussianPi i (-t))

/-- The supremum norm of a vector under `stdGaussianPi n` has a finite first moment. -/
lemma norm_integrable_stdGaussianPi :
    Integrable (fun w : Fin n → ℝ => ‖w‖) (stdGaussianPi n) := by
  -- Use ‖w‖ ≤ Σᵢ |wᵢ| for pi-norm (sup norm)
  apply Integrable.mono
    (integrable_finsetSum Finset.univ (fun i _ => integrable_abs_eval_stdGaussianPi i))
  · exact continuous_norm.aestronglyMeasurable
  · filter_upwards with w
    simp only [Real.norm_eq_abs]
    have h_sum_nonneg : 0 ≤ ∑ i : Fin n, |w i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    rw [abs_of_nonneg h_sum_nonneg, abs_of_nonneg (norm_nonneg _)]
    -- Pi norm is sup of coordinate norms: ‖w‖ = sup_i ‖w i‖
    -- We need: sup_i ‖w i‖ ≤ Σ_i |w i|
    have key : ∀ i : Fin n, ‖w i‖ ≤ ∑ j : Fin n, |w j| := fun i =>
      (Real.norm_eq_abs (w i)).symm ▸
        Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
    exact pi_norm_le_iff_of_nonneg h_sum_nonneg |>.mpr key

/-- Integrability of (w i)^2 over stdGaussianPi.
Uses the fact that exp(t * w_i) is integrable for all t, which implies all polynomial moments exist.
Key bound: |x|^2 ≤ 4 * max(exp(x), exp(-x)) ≤ 4 * (exp(x) + exp(-x)). -/
lemma integrable_sq_eval_stdGaussianPi (i : Fin n) :
    Integrable (fun w : Fin n → ℝ => (w i) ^ 2) (stdGaussianPi n) := by
  have h_exp_pos : Integrable (fun w : Fin n → ℝ => exp (w i)) (stdGaussianPi n) := by
    have h := integrable_exp_mul_eval_stdGaussianPi i 1
    convert h using 1; ext w; ring_nf
  have h_exp_neg : Integrable (fun w : Fin n → ℝ => exp (-(w i))) (stdGaussianPi n) := by
    have h := integrable_exp_mul_eval_stdGaussianPi i (-1)
    convert h using 1; ext w; ring_nf
  -- Use the bound |x|^p ≤ (p/t)^p * max(exp(t*x), exp(-t*x))
  -- With p=2, t=1: |x|² ≤ 4 * max(exp(x), exp(-x)) ≤ 4 * (exp(x) + exp(-x))
  apply Integrable.mono' ((h_exp_pos.add h_exp_neg).const_mul 4)
  · exact ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    have h_bound : |w i|^2 ≤ 4 * max (exp (w i)) (exp (-(w i))) := by
      have := ProbabilityTheory.rpow_abs_le_mul_max_exp_of_pos (w i) (p := 2) (t := 1)
        (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1)
      simp only [div_one, one_mul, neg_mul] at this
      convert this using 2 <;> norm_num
    have h_max_le : max (exp (w i)) (exp (-(w i))) ≤ exp (w i) + exp (-(w i)) := by
      rcases le_or_gt (exp (w i)) (exp (-(w i))) with h | h
      · simp only [max_eq_right h]; linarith [Real.exp_pos (w i)]
      · simp only [max_eq_left (le_of_lt h)]; linarith [Real.exp_pos (-(w i))]
    calc (w i) ^ 2 = |w i| ^ 2 := by rw [sq_abs]
      _ ≤ 4 * max (exp (w i)) (exp (-(w i))) := h_bound
      _ ≤ 4 * (exp (w i) + exp (-(w i))) := by linarith [h_max_le]

/-- Integral of coordinate projection equals 0 (since Gaussian has mean 0) -/
lemma integral_eval_stdGaussianPi (i : Fin n) :
    ∫ w, w i ∂(stdGaussianPi n) = 0 := by
  have hmeas : AEMeasurable (fun w : Fin n → ℝ => w i) (stdGaussianPi n) :=
    (measurable_pi_apply i).aemeasurable
  have hg : AEStronglyMeasurable id ((stdGaussianPi n).map (fun w => w i)) := by
    rw [map_eval_stdGaussianPi i]
    exact measurable_id.aestronglyMeasurable
  calc ∫ w, w i ∂(stdGaussianPi n)
      = ∫ x, id x ∂((stdGaussianPi n).map (fun w => w i)) := by
          rw [integral_map hmeas hg]; rfl
    _ = ∫ x, id x ∂(gaussianReal 0 1) := by rw [map_eval_stdGaussianPi i]
    _ = 0 := ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := 1)

/-- Expectation of linear combination is 0 -/
theorem integral_linear_stdGaussianPi_eq_zero (a : Fin n → ℝ) :
    ∫ w, ∑ i, a i * w i ∂(stdGaussianPi n) = 0 := by
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_eval_stdGaussianPi, mul_zero, Finset.sum_const_zero]
  · intro i _
    exact Integrable.const_mul (integrable_eval_stdGaussianPi i) (a i)

/-- For a positive threshold `u` and positive sum of coefficient squares, the probability that the
linear form exceeds its expectation by at least `u` under `stdGaussianPi n` is at most
`exp (-u^2 / (2 * ∑ i, (a i)^2))`. The expectation is zero. -/
theorem linear_centered_tail_bound_stdGaussianPi (a : Fin n → ℝ) (u : ℝ)
    (hu : 0 < u) (ha : 0 < ∑ i, (a i)^2) :
    (stdGaussianPi n
      {w | u ≤ (∑ i, a i * w i) - ∫ w', ∑ i, a i * w' i ∂(stdGaussianPi n)}).toReal ≤
      exp (-u^2 / (2 * ∑ i, (a i)^2)) := by
  rw [integral_linear_stdGaussianPi_eq_zero]
  simp only [sub_zero]
  exact linear_tail_bound_stdGaussianPi a u hu ha

/-- The Euclidean length of a vector of independent standard Gaussians is integrable.
The square root of the sum of squares is dominated by one plus that sum. -/
lemma integrable_euclideanNorm_stdGaussianPi (n : ℕ) :
    Integrable (fun w : Fin n → ℝ => Real.sqrt (∑ i, w i ^ 2)) (stdGaussianPi n) := by
  -- Strategy: √(∑ wᵢ²) ≤ 1 + ∑ wᵢ², and ∑ wᵢ² is integrable under Gaussian product measure
  -- First, the sum of squares is integrable (using integrable_sq_eval_stdGaussianPi)
  have h_sum_sq_int : Integrable (fun w : Fin n → ℝ => ∑ i, w i ^ 2) (stdGaussianPi n) := by
    apply integrable_finsetSum
    intro i _
    exact integrable_sq_eval_stdGaussianPi i
  -- Bound: √x ≤ 1 + x for x ≥ 0
  have h_sqrt_bound : ∀ x : ℝ, 0 ≤ x → Real.sqrt x ≤ 1 + x := by
    intro x hx
    by_cases hx1 : x ≤ 1
    · -- For x ≤ 1, √x ≤ 1 ≤ 1 + x
      calc Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
        _ ≤ 1 + x := by linarith
    · -- For x > 1, √x ≤ x ≤ 1 + x
      push Not at hx1
      calc Real.sqrt x ≤ x := by rw [Real.sqrt_le_left (by linarith : 0 ≤ x)]; nlinarith
        _ ≤ 1 + x := by linarith
  -- Apply integrability
  apply Integrable.mono' ((integrable_const (1 : ℝ)).add h_sum_sq_int)
  · -- AEStronglyMeasurable
    apply Measurable.aestronglyMeasurable
    apply Measurable.sqrt
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).pow_const 2
  · -- ae bound
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, w i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simp only [Pi.add_apply]
    exact h_sqrt_bound _ hsum_nonneg

end GaussianMeasure

namespace GaussianSobolev

open GaussianMeasure

variable {n : ℕ}

/-- The standard Gaussian on finite-dimensional Euclidean space assigns positive measure
to every nonempty open set. -/
instance stdGaussianE_isOpenPosMeasure : (stdGaussianE n).IsOpenPosMeasure := by
  unfold stdGaussianE GaussianMeasure.stdGaussianPi
  apply Continuous.isOpenPosMeasure_map
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.surjective

end GaussianSobolev
