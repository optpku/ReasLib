/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Monovary
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Covariance
public import ReasLib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covariance of real random variables

Independent random variables are uncorrelated under the relevant integrability
hypotheses. Covariance expands bilinearly for finite affine combinations, and
its square is bounded by the product of the variances for square-integrable
variables. Equality holds exactly when the variables satisfy a nontrivial
affine relation almost surely.

The module also expresses covariance as half the integral of a product of
pairwise differences under the product law. This gives nonnegative covariance
for functions that vary in the same direction, including two nondecreasing
functions of a common real random variable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 5 and 17.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

universe u v

namespace ProbabilityTheory

/-- The covariance between distinct components of a mutually independent
real-valued family is zero if every component is square-integrable with respect
to the common measure. -/
theorem iIndepFun.covariance_eq_zero
    {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    (h_memLp : ∀ i, MeasureTheory.MemLp (X i) 2 μ) {i j : ι} (hij : i ≠ j) :
    cov[X i, X j; μ] = 0 :=
  (h_indep.indepFun hij).covariance_eq_zero (h_memLp i) (h_memLp j)

open MeasureTheory
open scoped ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Two real random variables are uncorrelated if they are square integrable and their covariance
vanishes. -/
@[expose] def IsUncorrelated (X Y : Ω → ℝ) (μ : Measure Ω) : Prop :=
  MemLp X 2 μ ∧ MemLp Y 2 μ ∧ cov[X, Y; μ] = 0

/-- Independent square-integrable real random variables are uncorrelated because their covariance
vanishes. -/
theorem IndepFun.isUncorrelated {μ : Measure Ω} {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    IsUncorrelated X Y μ :=
  ⟨hX, hY, hXY.covariance_eq_zero hX hY⟩

/-- For square-integrable real random variables, failing to be uncorrelated means that the
covariance is nonzero. -/
theorem not_isUncorrelated_iff {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ¬ IsUncorrelated X Y μ ↔ cov[X, Y; μ] ≠ 0 := by
  simp [IsUncorrelated, hX, hY]

variable {μ : Measure Ω} {X Y : Ω → ℝ}

/-- Covariance is unchanged when either random variable is replaced by an almost-everywhere
equal function under the same measure. -/
theorem covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  -- Rewrite both expectations by almost-sure equality, then rewrite the integrand pointwise.
  have hIntX : μ[X] = μ[X'] := MeasureTheory.integral_congr_ae hX
  have hIntY : μ[Y] = μ[Y'] := MeasureTheory.integral_congr_ae hY
  rw [ProbabilityTheory.covariance, ProbabilityTheory.covariance]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hωX hωY
  simp [hωX, hωY, hIntX, hIntY]

/-- The self-covariance of a square-integrable real random variable is nonnegative. -/
theorem covariance_self_nonneg {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    0 ≤ cov[X, X; μ] := by
  rw [covariance_self hX.aemeasurable]
  exact variance_nonneg X μ

section

variable [IsProbabilityMeasure μ]

open scoped BigOperators

/-- Under a probability measure, covariance with a real random variable that is almost
surely equal to a constant is zero. -/
theorem covariance_eq_zero_of_ae_eq_const_right {X Y : Ω → ℝ} {c : ℝ}
    (hY : Y =ᵐ[μ] fun _ ↦ c) :
    cov[X, Y; μ] = 0 := by
  calc
    cov[X, Y; μ] = cov[X, fun _ ↦ c; μ] := covariance_congr_ae Filter.EventuallyEq.rfl hY
    _ = 0 := covariance_const_right c

/-- Under a probability measure, the covariance of two affine finite linear combinations of
square-integrable real random variables is the double sum of their pairwise covariances
weighted by the products of the corresponding coefficients. -/
theorem covariance_affine_sum {m n : ℕ} {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (α : Fin m → ℝ) (β : Fin n → ℝ) (d e : ℝ) :
    cov[fun ω ↦ d + ∑ i, α i * X i ω, fun ω ↦ e + ∑ j, β j * Y j ω; μ] =
      ∑ i, ∑ j, α i * β j * cov[X i, Y j; μ] := by
  let X' : Fin m → Ω → ℝ := fun i ω ↦ α i * X i ω
  let Y' : Fin n → Ω → ℝ := fun j ω ↦ β j * Y j ω
  have hX' : ∀ i, MemLp (X' i) 2 μ := fun i ↦ (hX i).const_mul (α i)
  have hY' : ∀ j, MemLp (Y' j) 2 μ := fun j ↦ (hY j).const_mul (β j)
  have hsumX_memLp : MemLp (fun ω ↦ ∑ i, X' i ω) 2 μ := by
    convert memLp_finsetSum' Finset.univ (fun i _ ↦ hX' i) using 1
    ext ω
    simp only [Finset.sum_apply]
  have hsumY_memLp : MemLp (fun ω ↦ ∑ j, Y' j ω) 2 μ := by
    convert memLp_finsetSum' Finset.univ (fun j _ ↦ hY' j) using 1
    ext ω
    simp only [Finset.sum_apply]
  have hsumX : Integrable (fun ω ↦ ∑ i, X' i ω) μ := hsumX_memLp.integrable (by simp)
  have hsumY : Integrable (fun ω ↦ ∑ j, Y' j ω) μ := hsumY_memLp.integrable (by simp)
  change cov[fun ω ↦ d + ∑ i, X' i ω, fun ω ↦ e + ∑ j, Y' j ω; μ] = _
  rw [covariance_const_add_left hsumX d, covariance_const_add_right hsumY e,
    covariance_fun_sum_fun_sum hX' hY']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change cov[fun ω ↦ α i * X i ω, fun ω ↦ β j * Y j ω; μ] = _
  rw [covariance_const_mul_left, covariance_const_mul_right]
  ring

end

section

variable [IsProbabilityMeasure μ]

private lemma centered_linear_combo_memLp (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (a b : ℝ) :
    MemLp (fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y])) 2 μ := by
  -- Centering preserves `L²`, and scalar multiples and sums stay in `L²`.
  exact ((hX.sub (memLp_const (μ[X]))).const_mul a).add
    ((hY.sub (memLp_const (μ[Y]))).const_mul b)

private lemma integral_centered_linear_combo_eq_zero (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (a b : ℝ) :
    μ[fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y])] = 0 := by
  -- Expand the integral and use that each centered variable has expectation `0`.
  have hXint : Integrable X μ := hX.integrable (by simp)
  have hYint : Integrable Y μ := hY.integrable (by simp)
  rw [integral_add]
  · rw [integral_const_mul, integral_const_mul]
    rw [integral_sub hXint (integrable_const _), integral_sub hYint (integrable_const _)]
    simp
  · exact ((hX.sub (memLp_const (μ[X]))).const_mul a).integrable (by simp)
  · exact ((hY.sub (memLp_const (μ[Y]))).const_mul b).integrable (by simp)

/-- For square-integrable real variables under a probability measure, the variance of a centered
linear combination is the quadratic form given by their variances and covariance. -/
private lemma variance_centered_linear_combo (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (a b : ℝ) :
    Var[fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y]); μ]
      = a ^ 2 * Var[X; μ] + 2 * a * b * cov[X, Y; μ] + b ^ 2 * Var[Y; μ] := by
  -- Apply the variance-of-a-sum identity to the centered summands and then remove the centering.
  have hXc : MemLp (fun ω ↦ X ω - μ[X]) 2 μ := hX.sub (memLp_const _)
  have hYc : MemLp (fun ω ↦ Y ω - μ[Y]) 2 μ := hY.sub (memLp_const _)
  calc
    Var[fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y]); μ]
        = Var[fun ω ↦ a * (X ω - μ[X]); μ]
          + 2 * cov[fun ω ↦ a * (X ω - μ[X]), fun ω ↦ b * (Y ω - μ[Y]); μ]
          + Var[fun ω ↦ b * (Y ω - μ[Y]); μ] := by
            exact variance_fun_add (hXc.const_mul a) (hYc.const_mul b)
    _ = a ^ 2 * Var[fun ω ↦ X ω - μ[X]; μ]
          + 2 * (a * (b * cov[fun ω ↦ X ω - μ[X], fun ω ↦ Y ω - μ[Y]; μ]))
          + b ^ 2 * Var[fun ω ↦ Y ω - μ[Y]; μ] := by
            rw [variance_const_mul, covariance_const_mul_left, covariance_const_mul_right,
              variance_const_mul]
    _ = a ^ 2 * Var[X; μ] + 2 * (a * (b * cov[X, Y; μ])) + b ^ 2 * Var[Y; μ] := by
            simp [variance_sub_const, covariance_sub_const_left, covariance_sub_const_right,
              hX.aestronglyMeasurable, hY.aestronglyMeasurable,
              hX.integrable (by simp), hY.integrable (by simp)]
    _ = a ^ 2 * Var[X; μ] + 2 * a * b * cov[X, Y; μ] + b ^ 2 * Var[Y; μ] := by ring

/-- A centered linear combination of two square-integrable real variables under a probability
measure has variance zero exactly when it vanishes almost surely. -/
private lemma variance_eq_zero_iff_ae_zero_centered_linear_combo
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (a b : ℝ) :
    Var[fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y]); μ] = 0 ↔
      (fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y])) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
  let Z : Ω → ℝ := fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y])
  have hZ : MemLp Z 2 μ := centered_linear_combo_memLp hX hY a b
  have hIntZero : μ[Z] = 0 := integral_centered_linear_combo_eq_zero hX hY a b
  change Var[Z; μ] = 0 ↔ Z =ᵐ[μ] fun _ ↦ (0 : ℝ)
  rw [variance_eq_zero_iff_ae_eq_integral hZ, hIntZero]

end

/-- A linear combination of the centered variables vanishes almost everywhere exactly when
the same combination of the original variables equals the corresponding combination of their
expectations almost everywhere. -/
private lemma ae_centered_relation_iff_ae_affine_relation (a b : ℝ) :
    ((fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y])) =ᵐ[μ] fun _ ↦ (0 : ℝ)) ↔
      ((fun ω ↦ a * X ω + b * Y ω) =ᵐ[μ] fun _ ↦ a * μ[X] + b * μ[Y]) := by
  constructor
  · intro h
    -- Move the expectation terms to the right-hand side.
    filter_upwards [h] with ω hω
    linarith only [hω]
  · intro h
    -- Move the constant term back to recover the centered relation.
    filter_upwards [h] with ω hω
    linarith only [hω]

section

variable [IsProbabilityMeasure μ]

-- Proof sketch: apply the nonnegativity of `Var[fun ω ↦ X ω + θ * Y ω; μ]` with the optimizing
-- choice `θ = -cov[X, Y; μ] / Var[Y; μ]` when `Var[Y; μ] ≠ 0`; if `Var[Y; μ] = 0`, the claim is
-- immediate from the variance-zero case.
/-- The squared covariance of two square-integrable real random variables under a probability
measure is at most the product of their variances, by Cauchy–Schwarz. -/
theorem covariance_sq_le_variance_mul_variance (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  by_cases hVarY : Var[Y; μ] = 0
  · -- If `Y` is almost surely constant, then the covariance vanishes.
    have hAeY : ∀ᵐ ω ∂μ, Y ω = μ[Y] := (variance_eq_zero_iff_ae_eq_integral hY).mp hVarY
    have hCovZero : cov[X, Y; μ] = 0 := by
      rw [ProbabilityTheory.covariance]
      calc
        ∫ ω, (X ω - μ[X]) * (Y ω - μ[Y]) ∂μ = ∫ ω, (0 : ℝ) ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hAeY] with ω hω
          simp [hω]
        _ = 0 := by simp
    simp [hVarY, hCovZero]
  · -- Otherwise, use the textbook optimizing coefficient `θ = -cov[X,Y] / Var[Y]`.
    let θ : ℝ := -cov[X, Y; μ] / Var[Y; μ]
    have hNonneg : 0 ≤ Var[fun ω ↦ X ω + θ * Y ω; μ] := variance_nonneg _ _
    have hExpand :
        Var[fun ω ↦ X ω + θ * Y ω; μ]
          = Var[X; μ] + 2 * θ * cov[X, Y; μ] + θ ^ 2 * Var[Y; μ] := by
      calc
        Var[fun ω ↦ X ω + θ * Y ω; μ]
            = Var[X; μ] + 2 * cov[X, fun ω ↦ θ * Y ω; μ] + Var[fun ω ↦ θ * Y ω; μ] := by
              exact variance_fun_add hX (hY.const_mul θ)
        _ = Var[X; μ] + 2 * (θ * cov[X, Y; μ]) + Var[fun ω ↦ θ * Y ω; μ] := by
              rw [covariance_const_mul_right]
        _ = Var[X; μ] + 2 * (θ * cov[X, Y; μ]) + θ ^ 2 * Var[Y; μ] := by
              rw [variance_const_mul]
        _ = Var[X; μ] + 2 * θ * cov[X, Y; μ] + θ ^ 2 * Var[Y; μ] := by ring
    have hMulNonneg : 0 ≤ Var[fun ω ↦ X ω + θ * Y ω; μ] * Var[Y; μ] := by
      exact mul_nonneg hNonneg (variance_nonneg _ _)
    rw [hExpand] at hMulNonneg
    have hEval :
        (Var[X; μ] + 2 * θ * cov[X, Y; μ] + θ ^ 2 * Var[Y; μ]) * Var[Y; μ]
          = Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2 := by
      -- Clearing the denominator turns the quadratic expression into the desired difference.
      dsimp [θ]
      field_simp [hVarY]
      ring
    rw [hEval] at hMulNonneg
    linarith

-- Proof sketch: analyze the equality case in the quadratic-variance argument for the inequality; this
-- reduces equality to the vanishing of the variance of a suitable linear combination of the
-- centered variables, and then variance zero identifies almost-sure constancy.
/-- For square-integrable real random variables under a probability measure, equality in
covariance Cauchy–Schwarz holds exactly when the centered variables are almost surely linearly
dependent. -/
theorem covariance_sq_eq_variance_mul_variance_iff_ae_centered_relation
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 = Var[X; μ] * Var[Y; μ] ↔
      ∃ a b : ℝ,
        0 < |a| + |b| ∧
          (fun ω ↦ a * (X ω - μ[X]) + b * (Y ω - μ[Y])) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
  constructor
  · intro hEq
    by_cases hVarY : Var[Y; μ] = 0
    · -- If `Y` has variance `0`, the centered relation is witnessed by `(a,b) = (0,1)`.
      have hAeY : ∀ᵐ ω ∂μ, Y ω = μ[Y] := (variance_eq_zero_iff_ae_eq_integral hY).mp hVarY
      refine ⟨0, 1, by norm_num, ?_⟩
      filter_upwards [hAeY] with ω hω
      simp [hω]
    · -- In the nondegenerate branch, equality forces the minimizing centered combination to have
      -- variance `0`.
      let θ : ℝ := -cov[X, Y; μ] / Var[Y; μ]
      have hVarZero : Var[fun ω ↦ (X ω - μ[X]) + θ * (Y ω - μ[Y]); μ] = 0 := by
        have hVar :
            Var[fun ω ↦ (X ω - μ[X]) + θ * (Y ω - μ[Y]); μ]
              = Var[X; μ] + 2 * θ * cov[X, Y; μ] + θ ^ 2 * Var[Y; μ] := by
          simpa using variance_centered_linear_combo hX hY 1 θ
        rw [hVar]
        have hθ : θ * Var[Y; μ] = -cov[X, Y; μ] :=
          div_mul_cancel₀ _ hVarY
        apply mul_right_cancel₀ hVarY
        calc
          (Var[X; μ] + 2 * θ * cov[X, Y; μ] + θ ^ 2 * Var[Y; μ]) * Var[Y; μ]
              = Var[X; μ] * Var[Y; μ] + 2 * cov[X, Y; μ] * (θ * Var[Y; μ])
                  + (θ * Var[Y; μ]) ^ 2 := by ring
          _ = 0 * Var[Y; μ] := by rw [hθ, ← hEq]; ring
      refine ⟨1, θ, by positivity, ?_⟩
      simpa using
        (variance_eq_zero_iff_ae_zero_centered_linear_combo hX hY 1 θ).1
          (by simpa using hVarZero)
  · rintro ⟨a, b, hab, hRel⟩
    by_cases hb : b = 0
    · -- If `b = 0`, then the relation forces the centered version of `X` to vanish a.s.
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, hb] at hab
        norm_num at hab
      have hAeXScaled : (fun ω ↦ a * (X ω - μ[X])) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        simpa [hb] using hRel
      have hAeX : (fun ω ↦ X ω - μ[X]) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hAeXScaled] with ω hω
        have : X ω - μ[X] = 0 := (mul_eq_zero.mp hω).resolve_left ha
        simpa using this
      have hVarXCentered : Var[fun ω ↦ X ω - μ[X]; μ] = 0 := by
        rw [variance_congr hAeX]
        exact variance_zero μ
      have hVarX : Var[X; μ] = 0 := by
        simpa [variance_sub_const hX.aestronglyMeasurable] using hVarXCentered
      have hIneq := covariance_sq_le_variance_mul_variance hX hY
      have hCovSq : cov[X, Y; μ] ^ 2 = 0 := by
        have hLeZero : cov[X, Y; μ] ^ 2 ≤ 0 := by
          simpa [hVarX] using hIneq
        exact le_antisymm hLeZero (sq_nonneg _)
      simp [hVarX, hCovSq]
    · -- If `b ≠ 0`, solve the relation for the centered version of `Y` and compute variance and
      -- covariance from the scalar-multiple formulas.
      have hAeY :
          (fun ω ↦ Y ω - μ[Y]) =ᵐ[μ] fun ω ↦ (-a / b) * (X ω - μ[X]) := by
        filter_upwards [hRel] with ω hω
        change a * (X ω - μ[X]) + b * (Y ω - μ[Y]) = 0 at hω
        change Y ω - μ[Y] = (-a / b) * (X ω - μ[X])
        rw [div_mul_eq_mul_div, eq_div_iff hb]
        linarith only [hω]
      have hVarY' : Var[Y; μ] = (-a / b) ^ 2 * Var[X; μ] := by
        calc
          Var[Y; μ] = Var[fun ω ↦ Y ω - μ[Y]; μ] := by
            rw [variance_sub_const hY.aestronglyMeasurable]
          _ = Var[fun ω ↦ (-a / b) * (X ω - μ[X]); μ] := by
            rw [variance_congr hAeY]
          _ = (-a / b) ^ 2 * Var[fun ω ↦ X ω - μ[X]; μ] := by
            rw [variance_const_mul]
          _ = (-a / b) ^ 2 * Var[X; μ] := by
            rw [variance_sub_const hX.aestronglyMeasurable]
      have hCov : cov[X, Y; μ] = (-a / b) * Var[X; μ] := by
        calc
          cov[X, Y; μ] = cov[fun ω ↦ X ω - μ[X], fun ω ↦ Y ω - μ[Y]; μ] := by
            rw [← covariance_sub_const_left (hX.integrable (by simp)) (μ[X])]
            rw [← covariance_sub_const_right (hY.integrable (by simp)) (μ[Y])]
          _ = cov[fun ω ↦ X ω - μ[X], fun ω ↦ (-a / b) * (X ω - μ[X]); μ] := by
            exact covariance_congr_ae (Filter.EventuallyEq.rfl) hAeY
          _ = (-a / b) * cov[fun ω ↦ X ω - μ[X], fun ω ↦ X ω - μ[X]; μ] := by
            rw [covariance_const_mul_right]
          _ = (-a / b) * Var[fun ω ↦ X ω - μ[X]; μ] := by
            rw [covariance_self (X := fun ω ↦ X ω - μ[X])
              (hX.sub (memLp_const (μ[X]))).aemeasurable]
          _ = (-a / b) * Var[X; μ] := by
            rw [variance_sub_const hX.aestronglyMeasurable]
      calc
        cov[X, Y; μ] ^ 2 = ((-a / b) * Var[X; μ]) ^ 2 := by rw [hCov]
        _ = Var[X; μ] * ((-a / b) ^ 2 * Var[X; μ]) := by ring
        _ = Var[X; μ] * Var[Y; μ] := by rw [hVarY']

-- Proof sketch: rewrite the centered linear relation from the previous theorem by expanding the
-- centered variables and moving the constant term to the right-hand side; conversely, subtract the
-- expectation-determined constant to recover the centered form.
/-- For square-integrable real random variables under a probability measure, equality in
covariance Cauchy–Schwarz holds exactly when the variables satisfy a nontrivial almost-sure affine
relation whose constant is the corresponding linear combination of their expectations. -/
theorem covariance_sq_eq_variance_mul_variance_iff_ae_affine_relation
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 = Var[X; μ] * Var[Y; μ] ↔
      ∃ a b : ℝ,
        0 < |a| + |b| ∧
          (fun ω ↦ a * X ω + b * Y ω) =ᵐ[μ] fun _ ↦ a * μ[X] + b * μ[Y] := by
  constructor
  · intro hEq
    -- Convert the centered equality criterion into the affine form.
    rcases (covariance_sq_eq_variance_mul_variance_iff_ae_centered_relation hX hY).1 hEq with
      ⟨a, b, hab, hCentered⟩
    exact ⟨a, b, hab, (ae_centered_relation_iff_ae_affine_relation a b).1 hCentered⟩
  · rintro ⟨a, b, hab, hAffine⟩
    -- Recenter the affine relation and apply the equality criterion.
    exact
      (covariance_sq_eq_variance_mul_variance_iff_ae_centered_relation hX hY).2
        ⟨a, b, hab, (ae_centered_relation_iff_ae_affine_relation a b).2 hAffine⟩

end

/-- For two independent draws from the same probability law, the covariance of the
first-minus-second differences of two square-integrable functions is twice their original
covariance. -/
theorem covariance_prod_sub_sub [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    cov[fun p : Ω × Ω ↦ f p.1 - f p.2, fun p : Ω × Ω ↦ g p.1 - g p.2; μ.prod μ] =
      2 * cov[f, g; μ] := by
  have hfst : HasLaw (Prod.fst : Ω × Ω → Ω) μ (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μ) (ν := μ)).map_eq⟩
  have hsnd : HasLaw (Prod.snd : Ω × Ω → Ω) μ (μ.prod μ) :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := μ) (ν := μ)).map_eq⟩
  have hfst_fst :
      cov[fun p : Ω × Ω ↦ f p.1, fun p : Ω × Ω ↦ g p.1; μ.prod μ] = cov[f, g; μ] :=
    hfst.covariance_fun_comp hf.aemeasurable hg.aemeasurable
  have hsnd_snd :
      cov[fun p : Ω × Ω ↦ f p.2, fun p : Ω × Ω ↦ g p.2; μ.prod μ] = cov[f, g; μ] :=
    hsnd.covariance_fun_comp hf.aemeasurable hg.aemeasurable
  have hfst_snd :
      cov[fun p : Ω × Ω ↦ f p.1, fun p : Ω × Ω ↦ g p.2; μ.prod μ] = 0 :=
    covariance_fst_snd_prod hf hg
  have hsnd_fst :
      cov[fun p : Ω × Ω ↦ f p.2, fun p : Ω × Ω ↦ g p.1; μ.prod μ] = 0 := by
    rw [covariance_comm]
    exact covariance_fst_snd_prod hg hf
  rw [covariance_fun_sub_fun_sub (hf.comp_fst μ) (hf.comp_snd μ) (hg.comp_fst μ)
    (hg.comp_snd μ), hfst_fst, hfst_snd, hsnd_fst, hsnd_snd]
  ring

/-- Two square-integrable real functions that monovary have nonnegative covariance under a
probability measure. Their pairwise differences have nonnegative product, whose expectation
under the product law equals twice the covariance. -/
theorem covariance_nonneg_of_monovary [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hfg : Monovary f g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    0 ≤ cov[f, g; μ] := by
  have hfst : HasLaw (Prod.fst : Ω × Ω → Ω) μ (μ.prod μ) :=
    ⟨measurable_fst.aemeasurable, (measurePreserving_fst (μ := μ) (ν := μ)).map_eq⟩
  have hsnd : HasLaw (Prod.snd : Ω × Ω → Ω) μ (μ.prod μ) :=
    ⟨measurable_snd.aemeasurable, (measurePreserving_snd (μ := μ) (ν := μ)).map_eq⟩
  have hmean {k : Ω → ℝ} (hk : MemLp k 2 μ) :
      (μ.prod μ)[fun p : Ω × Ω ↦ k p.1 - k p.2] = 0 := by
    -- Both coordinates have law `μ`, so the expectations cancel.
    rw [integral_sub ((hk.comp_fst μ).integrable (by norm_num))
      ((hk.comp_snd μ).integrable (by norm_num))]
    exact sub_eq_zero.mpr
      ((hfst.integral_comp hk.aestronglyMeasurable).trans
        (hsnd.integral_comp hk.aestronglyMeasurable).symm)
  have hF : MemLp (fun p : Ω × Ω ↦ f p.1 - f p.2) 2 (μ.prod μ) :=
    (hf.comp_fst μ).sub (hf.comp_snd μ)
  have hG : MemLp (fun p : Ω × Ω ↦ g p.1 - g p.2) 2 (μ.prod μ) :=
    (hg.comp_fst μ).sub (hg.comp_snd μ)
  have hcov :
      0 ≤ cov[fun p : Ω × Ω ↦ f p.1 - f p.2, fun p : Ω × Ω ↦ g p.1 - g p.2; μ.prod μ] := by
    rw [covariance_eq_sub hF hG, hmean hf, hmean hg, zero_mul, sub_zero]
    exact integral_nonneg fun p ↦ hfg.sub_mul_sub_nonneg p.2 p.1
  rw [covariance_prod_sub_sub hf hg] at hcov
  linarith only [hcov]

/-- The covariance of two nondecreasing real functions under a probability law on `ℝ`
is nonnegative when both functions are square-integrable. -/
theorem covariance_nonneg_of_monotone {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hf_sq : MemLp f 2 ν) (hg_sq : MemLp g 2 ν) :
    0 ≤ cov[f, g; ν] :=
  covariance_nonneg_of_monovary (hf.monovary hg) hf_sq hg_sq

/-- Two nondecreasing transforms of the same almost-everywhere measurable real random variable
have nonnegative covariance when both transforms are square-integrable under the ambient
probability measure. -/
theorem covariance_monotone_comp_nonneg [IsProbabilityMeasure μ] {X : Ω → ℝ} {f g : ℝ → ℝ}
    (_hX : AEMeasurable X μ) (hf : Monotone f) (hg : Monotone g)
    (hf_sq : MemLp (fun ω ↦ f (X ω)) 2 μ) (hg_sq : MemLp (fun ω ↦ g (X ω)) 2 μ) :
    0 ≤ cov[fun ω ↦ f (X ω), fun ω ↦ g (X ω); μ] :=
  covariance_nonneg_of_monovary ((hf.monovary hg).comp_right X) hf_sq hg_sq

/-- Two nondecreasing transforms of a real random variable have nonnegative covariance if both
transforms are square-integrable under the law of the variable. -/
theorem HasLaw.covariance_nonneg_of_monotone_comp [IsProbabilityMeasure μ]
    {ν : Measure ℝ} {X : Ω → ℝ} (hX : HasLaw X ν μ) {f g : ℝ → ℝ}
    (hf : Monotone f) (hg : Monotone g) (hf_sq : MemLp f 2 ν) (hg_sq : MemLp g 2 ν) :
    0 ≤ cov[fun ω ↦ f (X ω), fun ω ↦ g (X ω); μ] := by
  rw [← hX.map_eq] at hf_sq hg_sq
  exact covariance_monotone_comp_nonneg hX.aemeasurable hf hg
    (hf_sq.comp_of_map hX.aemeasurable) (hg_sq.comp_of_map hX.aemeasurable)

end ProbabilityTheory
