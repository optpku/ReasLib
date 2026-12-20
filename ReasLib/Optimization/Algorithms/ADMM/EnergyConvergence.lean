/-
Copyright (c) 2026 ReasLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import ReasLib.Optimization.Algorithms.ADMM.PotentialDescent
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Convergence from a vanishing ADMM energy

A vanishing energy that bounds positive multiples of the squared multiplier
error and the squared second-block image error forces both errors to vanish.
If the feasibility residual also vanishes, the first-block image error tends
to zero by subtraction.

Antilipschitz bounds on both constraint maps then give convergence of both
primal blocks. Together with the multiplier limit this yields convergence in
the product topology along the given filter.
-/

public section
noncomputable section
open Filter Topology
open scoped NNReal

namespace ADMM

private lemma tendsto_zero_of_sq_norm_le {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι}
    {z : ι → E} {V : ι → ℝ} {a : ℝ} (ha : 0 < a)
    (hV : Tendsto V l (𝓝 0)) (hz : ∀ᶠ n in l, a * ‖z n‖ ^ 2 ≤ V n) :
    Tendsto z l (𝓝 0) := by
  have hsq : Tendsto (fun n => ‖z n‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun n => sq_nonneg _))
      (hz.mono (fun n hn => (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hn)))
    simpa using hV.div_const a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa using hsq.sqrt

/-- A vanishing energy controls all three coordinates once it controls the multiplier
and the second block image and the feasibility residual vanishes. The operators need
only quantitative injectivity; no finite dimension, completeness or objective function
is part of this convergence step. The ordinary product topology is retained. -/
theorem tendsto_of_energy_tendsto_zero
    {ι E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι}
    (A₁ : E₁ →L[ℝ] F) (A₂ : E₂ →L[ℝ] F)
    {K₁ K₂ : ℝ≥0} (hA₁ : AntilipschitzWith K₁ A₁) (hA₂ : AntilipschitzWith K₂ A₂)
    {x₁ : ι → E₁} {x₂ : ι → E₂} {y : ι → F}
    {a₁ : E₁} {a₂ : E₂} {yStar : F} {V : ι → ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hV : Tendsto V l (𝓝 0))
    (hy : ∀ᶠ n in l, α * ‖y n - yStar‖ ^ 2 ≤ V n)
    (hx₂ : ∀ᶠ n in l, β * ‖A₂ (x₂ n - a₂)‖ ^ 2 ≤ V n)
    (hr : Tendsto (fun n => A₁ (x₁ n - a₁) + A₂ (x₂ n - a₂)) l (𝓝 0)) :
    Tendsto (fun n => (x₁ n, x₂ n, y n)) l (𝓝 (a₁, a₂, yStar)) := by
  have hy0 := tendsto_zero_of_sq_norm_le hα hV hy
  have hA₂0 := tendsto_zero_of_sq_norm_le hβ hV hx₂
  have hA₁0 : Tendsto (fun n => A₁ (x₁ n - a₁)) l (𝓝 0) := by
    simpa only [add_sub_cancel_right, sub_zero] using hr.sub hA₂0
  have hx₁0 : Tendsto (fun n => x₁ n - a₁) l (𝓝 0) :=
    (hA₁.isEmbedding A₁.continuous).tendsto_nhds_iff.mpr (by simpa only [Function.comp_def, map_zero] using hA₁0)
  have hx₂0 : Tendsto (fun n => x₂ n - a₂) l (𝓝 0) :=
    (hA₂.isEmbedding A₂.continuous).tendsto_nhds_iff.mpr (by simpa only [Function.comp_def, map_zero] using hA₂0)
  exact (tendsto_sub_nhds_zero_iff.mp hx₁0).prodMk_nhds
    ((tendsto_sub_nhds_zero_iff.mp hx₂0).prodMk_nhds (tendsto_sub_nhds_zero_iff.mp hy0))

end ADMM
