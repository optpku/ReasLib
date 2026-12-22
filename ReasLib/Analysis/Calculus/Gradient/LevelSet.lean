/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.TangentCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Gradients and tangent directions to level sets

At a differentiability point of a real-valued function on a real Hilbert space,
the gradient is orthogonal to every unit tangent direction to the level set
through that point. Along a converging sequence in the level set, the gradient
pairing with the normalized secant is the negative of the normalized Fréchet
remainder. The remainder tends to zero, giving orthogonality in the limit.
-/

open Filter
open scoped Gradient Topology

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- An affine-approximation remainder that is little-o of the distance to `xbar` tends
to zero after division by the secant length along any sequence converging to `xbar`. -/
private lemma affine_remainder_ratio_tendsto_zero_along_level_set_sequence
    {f : E → ℝ} {xbar g : E} {y : ℕ → E}
    (hrem : (fun z ↦ f z - (f xbar + inner ℝ g (z - xbar))) =o[𝓝 xbar] fun z ↦ ‖z - xbar‖)
    (hy : Tendsto y atTop (𝓝 xbar)) :
    Tendsto (fun k ↦ (f (y k) - (f xbar + inner ℝ g (y k - xbar))) / ‖y k - xbar‖)
      atTop (𝓝 0) := by
  -- Pull the little-o remainder along the convergent secant sequence and immediately translate it
  -- into convergence of the normalized scalar remainder.
  simpa [Function.comp] using (hrem.comp_tendsto hy).tendsto_div_nhds_zero

omit [CompleteSpace E] in
/-- Along a sequence on the level set through `xbar`, the inner product of `g` with each
normalized secant cancels the affine-approximation remainder divided by the secant length. -/
private lemma level_set_secant_inner_add_remainder_eq_zero
    {f : E → ℝ} {xbar g : E} {y : ℕ → E}
    (hy_ne : ∀ k, y k ≠ xbar)
    (hy_level : ∀ k, f (y k) = f xbar) :
    ∀ k,
      inner ℝ g (‖y k - xbar‖⁻¹ • (y k - xbar)) +
        (f (y k) - (f xbar + inner ℝ g (y k - xbar))) / ‖y k - xbar‖ = 0 := by
  intro k
  have hnorm_ne : ‖y k - xbar‖ ≠ 0 := by
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_ne k))
  -- Rewrite the exact level-set equality as the vanishing of the affine term plus remainder.
  have hsum :
      inner ℝ g (y k - xbar) +
          (f (y k) - (f xbar + inner ℝ g (y k - xbar))) = 0 := by
    linarith [hy_level k]
  -- Rewrite the target as the divided form of `hsum`.
  have htarget :
      inner ℝ g (‖y k - xbar‖⁻¹ • (y k - xbar)) +
        (f (y k) - (f xbar + inner ℝ g (y k - xbar))) / ‖y k - xbar‖ =
      (inner ℝ g (y k - xbar) +
          (f (y k) - (f xbar + inner ℝ g (y k - xbar)))) / ‖y k - xbar‖ := by
    calc
      inner ℝ g (‖y k - xbar‖⁻¹ • (y k - xbar)) +
          (f (y k) - (f xbar + inner ℝ g (y k - xbar))) / ‖y k - xbar‖ =
          ‖y k - xbar‖⁻¹ * inner ℝ g (y k - xbar) +
            (f (y k) - (f xbar + inner ℝ g (y k - xbar))) / ‖y k - xbar‖ := by
        rw [inner_smul_right]
      _ = (inner ℝ g (y k - xbar) +
            (f (y k) - (f xbar + inner ℝ g (y k - xbar)))) / ‖y k - xbar‖ := by
        field_simp [hnorm_ne]
  rw [htarget]
  simp [hsum]

/-- If `f` is differentiable at `xbar`, a limit of normalized secants to distinct points on
the level set through `xbar` is orthogonal to the gradient at `xbar`. -/
private lemma inner_gradient_eq_zero_of_level_set_secant_limit
    {f : E → ℝ} {xbar s : E} (hf : DifferentiableAt ℝ f xbar)
    {y : ℕ → E} (hy : Tendsto y atTop (𝓝 xbar))
    (hy_ne : ∀ k, y k ≠ xbar) (hy_level : ∀ k, f (y k) = f xbar)
    (hy_secant : Tendsto (fun k ↦ ‖y k - xbar‖⁻¹ • (y k - xbar)) atTop (𝓝 s)) :
    inner ℝ (∇ f xbar) s = 0 := by
  -- Translate differentiability into the textbook affine expansion with little-o remainder.
  have hrem :
      (fun z ↦ f z - (f xbar + inner ℝ (∇ f xbar) (z - xbar))) =o[𝓝 xbar]
        fun z ↦ ‖z - xbar‖ := by
    simpa [Asymptotics.isLittleO_norm_right, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      using
        (hasGradientAt_iff_isLittleO :
          HasGradientAt f (∇ f xbar) xbar ↔
            (fun z : E ↦ f z - f xbar - inner ℝ (∇ f xbar) (z - xbar)) =o[𝓝 xbar]
              fun z ↦ z - xbar).mp hf.hasGradientAt
  -- The remainder term disappears after normalization along the chosen sequence.
  have hratio :=
    affine_remainder_ratio_tendsto_zero_along_level_set_sequence hrem hy
  -- The normalized inner-product term converges by continuity of the inner product.
  have hcontinuous : Continuous (fun v : E ↦ inner ℝ (∇ f xbar) v) :=
    continuous_const.inner continuous_id
  have hinner :
      Tendsto (fun k ↦ inner ℝ (∇ f xbar) (‖y k - xbar‖⁻¹ • (y k - xbar)))
        atTop (𝓝 (inner ℝ (∇ f xbar) s)) := by
    exact hcontinuous.continuousAt.tendsto.comp hy_secant
  have hsum :
      Tendsto
        (fun k ↦
          inner ℝ (∇ f xbar) (‖y k - xbar‖⁻¹ • (y k - xbar)) +
            (f (y k) - (f xbar + inner ℝ (∇ f xbar) (y k - xbar))) / ‖y k - xbar‖)
        atTop (𝓝 (inner ℝ (∇ f xbar) s + 0)) :=
    hinner.add hratio
  -- The divided identity holds at every index, so the same sequence also converges to `0`.
  have hsum_zero :
      Tendsto
        (fun k ↦
          inner ℝ (∇ f xbar) (‖y k - xbar‖⁻¹ • (y k - xbar)) +
            (f (y k) - (f xbar + inner ℝ (∇ f xbar) (y k - xbar))) / ‖y k - xbar‖)
        atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ tendsto_const_nhds
    exact Eventually.of_forall fun k ↦
      (level_set_secant_inner_add_remainder_eq_zero hy_ne hy_level k).symm
  have hlimit : inner ℝ (∇ f xbar) s + 0 = 0 :=
    tendsto_nhds_unique hsum hsum_zero
  simpa using hlimit

/-- If `f` is differentiable at `xbar`, every unit tangent direction to the level set of
`f` through `xbar` is orthogonal to the gradient at `xbar`. -/
public theorem inner_gradient_eq_zero_of_mem_levelSetTangentDirections
    {f : E → ℝ} {xbar s : E} (hf : DifferentiableAt ℝ f xbar)
    (hs : s ∈ levelSetTangentDirections f xbar) :
    inner ℝ (∇ f xbar) s = 0 := by
  -- Express tangent-direction membership by a convergent sequence of normalized secants.
  rcases mem_levelSetTangentDirections_iff_exists_secants.mp hs with
    ⟨y, hy, hy_ne, hy_level, hy_secant⟩
  apply inner_gradient_eq_zero_of_level_set_secant_limit hf hy hy_ne
  · intro k
    simpa using hy_level k
  · exact hy_secant
