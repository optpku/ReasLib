/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Locally integrable powers and logarithms

A radial power with exponent greater than minus the dimension is locally
integrable for any additive Haar measure. This covers the inverse norm on the
complex plane and square integrability of inverse-distance bounds in dimension three.
-/

public section

open Filter MeasureTheory

theorem Real.abs_log_le_self_add_inv {r : ℝ} (hr : 0 ≤ r) :
    |Real.log r| ≤ r + r⁻¹ := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hr, inv_pos.mpr hr]⟩

namespace MeasureTheory

/-- Local integrability of a real function and its reciprocal controls the logarithm.
This also applies to functions with zeros, using the real logarithm's value at zero. -/
theorem LocallyIntegrable.log_of_inv {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : LocallyIntegrable f μ)
    (hi : LocallyIntegrable (fun x => (f x)⁻¹) μ) :
    LocallyIntegrable (fun x => Real.log (f x)) μ := by
  have h : LocallyIntegrable (fun x => ‖f x‖ + ‖(f x)⁻¹‖) μ :=
    fun x => ((hf x).norm).add (hi x).norm
  refine h.mono (Real.measurable_log.comp_aemeasurable
    hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa only [norm_inv, Real.norm_eq_abs, Real.log_abs] using
    (Real.abs_log_le_self_add_inv (abs_nonneg (f x))).trans (le_abs_self _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem locallyIntegrable_norm_rpow {p : ℝ} (hp : -(Module.finrank ℝ E : ℝ) < p) :
    LocallyIntegrable (fun x : E => ‖x‖ ^ p) μ := by
  rcases subsingleton_or_nontrivial E with he | he
  · apply Continuous.locallyIntegrable
    exact continuous_of_const fun x y => by rw [Subsingleton.elim x y]
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := -p)
    (Module.finrank_pos (R := ℝ)) (neg_lt.mp hp)
  · exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg, one_mul]
  · exact (measurable_norm.pow_const p).aestronglyMeasurable

theorem locallyIntegrable_inv_norm (hd : 1 < Module.finrank ℝ E) :
    LocallyIntegrable (fun x : E => ‖x‖⁻¹) μ := by
  simpa only [Real.rpow_neg_one] using
    (locallyIntegrable_norm_rpow (μ := μ) (p := -1) (by exact neg_lt_neg (by exact_mod_cast hd)))

/-- The logarithmic singularity is integrable even in dimension one.
We use the two powers with exponents `±1/2`. -/
theorem locallyIntegrable_log_norm :
    LocallyIntegrable (fun x : E => Real.log ‖x‖) μ := by
  rcases subsingleton_or_nontrivial E with he | he
  · apply Continuous.locallyIntegrable
    exact continuous_of_const fun x y => by rw [Subsingleton.elim x y]
  have hd : (1 : ℝ) ≤ Module.finrank ℝ E :=
    by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E) : 1 ≤ _)
  have hp := locallyIntegrable_norm_rpow (μ := μ) (p := 1 / 2) (by linarith)
  have hn : LocallyIntegrable (fun x : E => (‖x‖ ^ (1 / 2 : ℝ))⁻¹) μ := by
    simpa only [Real.rpow_neg (norm_nonneg _)] using
      (locallyIntegrable_norm_rpow (μ := μ) (p := -(1 / 2)) (by linarith))
  refine ((hp.log_of_inv hn).smul (2 : ℝ)).congr (Eventually.of_forall fun x => ?_)
  change 2 * Real.log (‖x‖ ^ (1 / 2 : ℝ)) = Real.log ‖x‖
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Real.log_rpow (norm_pos_iff.mpr hx)]
  ring

/-- A bound by `C / ‖x‖` yields local integrability of every subcritical natural power. -/
theorem locallyIntegrable_norm_pow_of_le_div_norm {F : Type*} [NormedAddCommGroup F]
    {f : E → F} {C : ℝ} {n : ℕ} (hn : n < Module.finrank ℝ E)
    (hf : AEStronglyMeasurable f μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C / ‖x‖) :
    LocallyIntegrable (fun x => ‖f x‖ ^ n) μ := by
  have hi := locallyIntegrable_norm_rpow (μ := μ) (p := -(n : ℝ))
    (neg_lt_neg (by exact_mod_cast hn))
  refine (hi.smul (C ^ n)).mono (by fun_prop) ?_
  filter_upwards [h] with x hx
  change ‖‖f x‖ ^ n‖ ≤ ‖C ^ n * ‖x‖ ^ (-(n : ℝ))‖
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow,
    Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx n).trans (le_abs_self _)

end MeasureTheory
