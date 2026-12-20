/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.EfronStein
import ReasLib.StatisticalLearning.GaussianLSI.Entropy

/-!
# Conditional Entropy for Product Spaces

Defines conditional entropy `condEntExceptCoord` for product probability spaces.

## Main Definitions

* `condEntExceptCoord`: Conditional entropy given all variables except coordinate i.

## Main Results

* `condEntExceptCoord_nonneg`: Conditional entropy is nonnegative (Jensen's inequality).
* `condExpExceptCoord_mul_log_integrable`: Integrability of E^{(i)}[f] · log(E^{(i)}[f]).
* `integral_condExpExceptCoord_mul_log`: Tower property for f log f.
-/

open MeasureTheory ProbabilityTheory Real Set Filter

open scoped ENNReal NNReal BigOperators

noncomputable section

namespace SubAddEnt

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]

/-!
## Definition of Conditional Entropy
-/

/-- Conditional entropy Ent^{(i)}(f)(x) = E^{(i)}[f log f](x) - E^{(i)}[f](x) · log(E^{(i)}[f](x)). -/
noncomputable def condEntExceptCoord (i : Fin n) (f : (Fin n → Ω) → ℝ) : (Fin n → Ω) → ℝ :=
  fun x => condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x -
           condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x)

/-!
## Basic Properties
-/

omit [∀ (i : Fin n), IsProbabilityMeasure (μs i)] in
/-- Conditional entropy is constant in coordinate i. -/
theorem condEntExceptCoord_update (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (x : Fin n → Ω) (y : Ω) :
    condEntExceptCoord (μs := μs) i f (Function.update x i y) =
    condEntExceptCoord (μs := μs) i f x := by
  unfold condEntExceptCoord
  rw [condExpExceptCoord_update, condExpExceptCoord_update]

/-! ## Nonnegativity of Conditional Entropy -/

/-- Conditional Jensen: E^{(i)}[φ(f)] ≥ φ(E^{(i)}[f]) for φ(t) = t log t. -/
theorem condExpExceptCoord_mul_log_ge_at (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_nn_slice : ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i)) :
    condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ≤
    condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x := by
  unfold condExpExceptCoord
  exact LogSobolev.jensen_mul_log (f := fun y => f (Function.update x i y))
    hf_nn_slice hf_slice_int hf_log_slice_int

/-- Jensen's inequality for coordinate averages holds at every point when every slice is
almost everywhere nonnegative and both the slice and its `t log t` transform are integrable. -/
theorem condExpExceptCoord_mul_log_ge (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn_slice : ∀ x, ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i))
    (x : Fin n → Ω) :
    condExpExceptCoord (μs := μs) i f x * log (condExpExceptCoord (μs := μs) i f x) ≤
    condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x :=
  condExpExceptCoord_mul_log_ge_at i f x (hf_nn_slice x) (hf_slice_int x) (hf_log_slice_int x)

/-- Pointwise nonnegativity of conditional entropy. -/
theorem condEntExceptCoord_nonneg_at (i : Fin n) (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω)
    (hf_nn_slice : ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i)) :
    0 ≤ condEntExceptCoord (μs := μs) i f x := by
  unfold condEntExceptCoord
  have h := condExpExceptCoord_mul_log_ge_at i f x hf_nn_slice hf_slice_int hf_log_slice_int
  linarith

/-- Conditional entropy is nonnegative at every point when every slice is almost everywhere
nonnegative and both the slice and its `t log t` transform are integrable. -/
theorem condEntExceptCoord_nonneg (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_nn_slice : ∀ x, ∀ᵐ y ∂(μs i), 0 ≤ f (Function.update x i y))
    (hf_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y)) (μs i))
    (hf_log_slice_int : ∀ x, Integrable (fun y => f (Function.update x i y) *
                                          log (f (Function.update x i y))) (μs i))
    (x : Fin n → Ω) :
    0 ≤ condEntExceptCoord (μs := μs) i f x :=
  condEntExceptCoord_nonneg_at i f x (hf_nn_slice x) (hf_slice_int x) (hf_log_slice_int x)

/-!
## Integrability Lemmas
-/

/-- Integrability of E^{(i)}[f] · log(E^{(i)}[f]) via Jensen's inequality. -/
lemma condExpExceptCoord_mul_log_integrable (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_meas : Measurable f)
    (hf_nn : 0 ≤ᵐ[Measure.pi μs] f)
    (hf_int : Integrable f (Measure.pi μs))
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                         log (condExpExceptCoord (μs := μs) i f x)) (Measure.pi μs) := by
  -- Define g = condExpExceptCoord i f for readability
  set g := condExpExceptCoord (μs := μs) i f
  -- Define h = condExpExceptCoord i (f * log f)
  set h := condExpExceptCoord (μs := μs) i (fun z => f z * log (f z))

  -- g is nonnegative a.e.
  have hg_nn : 0 ≤ᵐ[Measure.pi μs] g := condExpExceptCoord_nonneg_ae i f hf_nn

  -- h is integrable (by condExpExceptCoord_integrable)
  have hh_int : Integrable h (Measure.pi μs) := condExpExceptCoord_integrable i (fun z => f z * log (f z)) hf_log_int

  -- g is strongly measurable
  have hg_sm : StronglyMeasurable g :=
    condExpExceptCoord_stronglyMeasurable i f (hf_meas.stronglyMeasurable)

  -- g is measurable
  have hg_meas : Measurable g := hg_sm.measurable

  -- By Jensen's inequality: g * log g ≤ h a.e.
  have h_jensen : ∀ᵐ x ∂(Measure.pi μs), g x * log (g x) ≤ h x := by
    have hnn_ae := ae_nonneg_slice_of_ae_nonneg i f hf_nn
    have hint_ae := integrable_update_slice i f hf_int
    have hlogint_ae := integrable_update_slice i (fun z => f z * log (f z)) hf_log_int
    filter_upwards [hnn_ae, hint_ae, hlogint_ae] with x hnn hint hlogint
    exact condExpExceptCoord_mul_log_ge_at i f x hnn hint hlogint

  -- The bounding function: |h| + 1
  have hbound_int : Integrable (fun x => |h x| + 1) (Measure.pi μs) := hh_int.abs.add (integrable_const 1)

  -- g * log g is AEStronglyMeasurable
  have hglog_aesm : AEStronglyMeasurable (fun x => g x * log (g x)) (Measure.pi μs) :=
    (hg_meas.mul (measurable_log.comp hg_meas)).aestronglyMeasurable

  apply Integrable.mono' hbound_int hglog_aesm
  -- The bound: ‖g * log g‖ ≤ |h| + 1
  filter_upwards [hg_nn, h_jensen] with x hg_x_nn hj_x
  rw [Real.norm_eq_abs]
  -- Need: |g x * log (g x)| ≤ |h x| + 1
  by_cases hgx_le_one : g x ≤ 1
  · -- Case: g x ≤ 1
    by_cases hgx_pos : 0 < g x
    · -- 0 < g x ≤ 1: use |x log x| < 1
      have hbound : |g x * log (g x)| < 1 := by
        rw [mul_comm]
        exact Real.abs_log_mul_self_lt (g x) hgx_pos hgx_le_one
      linarith [abs_nonneg (h x)]
    · -- g x = 0 (since g x ≥ 0 and ¬(0 < g x))
      push Not at hgx_pos
      have hgx_zero : g x = 0 := le_antisymm hgx_pos hg_x_nn
      simp only [hgx_zero, zero_mul, abs_zero]
      linarith [abs_nonneg (h x)]
  · -- Case: g x > 1: g * log g ≥ 0 and g * log g ≤ h, so |g * log g| ≤ |h|
    push Not at hgx_le_one
    have hglog_nn : 0 ≤ g x * log (g x) := Real.mul_log_nonneg (le_of_lt hgx_le_one)
    have : |g x * log (g x)| = g x * log (g x) := abs_of_nonneg hglog_nn
    rw [this]
    calc g x * log (g x) ≤ h x := hj_x
      _ ≤ |h x| := le_abs_self _
      _ ≤ |h x| + 1 := by linarith

/-!
## Integral of Conditional Entropy
-/

/-- Tower property: ∫ E^{(i)}[f log f] dμ = ∫ f log f dμ. -/
lemma integral_condExpExceptCoord_mul_log (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs)) :
    ∫ x, condExpExceptCoord (μs := μs) i (fun z => f z * log (f z)) x ∂(Measure.pi μs) =
    ∫ x, f x * log (f x) ∂(Measure.pi μs) :=
  condExpExceptCoord_expectation i (fun z => f z * log (f z)) hf_log_int

/-!
## Conditional Entropy Integrable
-/

/-- Conditional entropy is integrable when both `f log f` and the coordinate average
multiplied by its logarithm are integrable with respect to the product measure. -/
lemma condEntExceptCoord_integrable' (i : Fin n) (f : (Fin n → Ω) → ℝ)
    (hf_log_int : Integrable (fun x => f x * log (f x)) (Measure.pi μs))
    (hEf_log_int : Integrable (fun x => condExpExceptCoord (μs := μs) i f x *
                                        log (condExpExceptCoord (μs := μs) i f x)) (Measure.pi μs)) :
    Integrable (condEntExceptCoord (μs := μs) i f) (Measure.pi μs) := by
  unfold condEntExceptCoord
  apply Integrable.sub
  · -- E^{(i)}[f log f] is integrable
    exact condExpExceptCoord_integrable i (fun z => f z * log (f z)) hf_log_int
  · -- E^{(i)}[f] * log(E^{(i)}[f]) is integrable
    exact hEf_log_int

end SubAddEnt

end
