/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.LpSeminorm.Power
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating a pointwise Parseval identity

Only the equality of squared norms is needed. In particular the target
spaces may be different for different indices, and there is no finiteness
assumption on the measure.
-/

public section

namespace MeasureTheory

open Filter

variable {ι P : Type*} [Countable ι] [MeasurableSpace P] {μ : Measure P}

/-- Integrating a series of nonnegative functions with integrable sum
preserves its sum. -/
theorem hasSum_integral_of_nonneg {F : ι → P → ℝ} {f : P → ℝ}
    (hf : Integrable f μ) (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (h₀ : ∀ i, 0 ≤ᵐ[μ] F i) (h : ∀ᵐ t ∂μ, HasSum (fun i => F i t) (f t)) :
    HasSum (fun i => ∫ t, F i t ∂μ) (∫ t, f t ∂μ) :=
  hasSum_integral_of_dominated_convergence F hF
    (fun i => (h₀ i).mono fun _ ht => (Real.norm_of_nonneg ht).le)
    (h.mono fun _ ht => ht.summable)
    (hf.congr (h.mono fun _ ht => ht.tsum_eq.symm)) h

namespace Lp

variable {X : Type*} [NormedAddCommGroup X]
    {Y : ι → Type*} [∀ i, NormedAddCommGroup (Y i)]

/-- The L² norm of a function from the L² norms of its components. -/
theorem hasSum_weighted_norm_sq_of_ae (u : Lp X 2 μ) (v : ∀ i, Lp (Y i) 2 μ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h : ∀ᵐ t ∂μ, HasSum (fun i => w i * ‖v i t‖ ^ 2) (‖u t‖ ^ 2)) :
    HasSum (fun i => w i * ‖v i‖ ^ 2) (‖u‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hs := hasSum_integral_of_nonneg (F := fun i t => w i * ‖v i t‖ ^ 2)
    hi (fun i => (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v i))).mp
      (Lp.memLp (v i))).const_mul _).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun _ => mul_nonneg (hw i) (sq_nonneg _)) h
  rw [Lp.norm_def, ← (Lp.memLp u).integral_norm_sq_eq_eLpNorm_toReal_sq]
  refine hs.congr_fun fun i => ?_
  rw [integral_const_mul, Lp.norm_def, (Lp.memLp (v i)).integral_norm_sq_eq_eLpNorm_toReal_sq]

/-- Real-valued components specified up to almost everywhere equality. -/
theorem hasSum_weighted_sq_of_coeff (u : Lp X 2 μ) (v : ι → Lp ℝ 2 μ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : X → ι → ℝ)
    (hc : ∀ x, HasSum (fun i => w i * c x i ^ 2) (‖x‖ ^ 2))
    (hv : ∀ i, v i =ᵐ[μ] fun t => c (u t) i) :
    HasSum (fun i => w i * ‖v i‖ ^ 2) (‖u‖ ^ 2) := by
  apply hasSum_weighted_norm_sq_of_ae (Y := fun _ => ℝ) u v hw
  filter_upwards [ae_all_iff.mpr hv] with t ht
  simpa only [ht, Real.norm_eq_abs, sq_abs] using hc (u t)

end Lp

end MeasureTheory
