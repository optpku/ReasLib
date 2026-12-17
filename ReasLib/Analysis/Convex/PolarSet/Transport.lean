/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.LinearAlgebra.Determinant.Projective
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Moving the base point of a polar body

The transition between two interior base points is a projective transformation.
Its Jacobian has exponent one higher than the dimension.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PolarVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Set E} {x z y d : E}

/-- The denominator of the projective transition is strictly positive. -/
theorem denom_pos (hz : z ∈ interior Q) (hy : y ∈ polarSetAt Q x) :
    0 < 1 - ⟪z - x, y⟫ := by
  have he : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z + t • (z - x) ∈ Q :=
    (show ContinuousAt (fun t : ℝ => z + t • (z - x)) 0 by fun_prop)
      (by simpa using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨t, ht, hm⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ) from self_mem_nhdsWithin).and (he.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi (0:ℝ) ∧ z + t • (z - x) ∈ Q).exists
  have hv := mem_polarSetAt_iff.mp hy _ hm
  rw [add_sub_right_comm, inner_add_right, real_inner_smul_right, real_inner_comm (z-x) y] at hv
  change 0 < t at ht
  nlinarith

/-- Projective change of coordinates for a displacement of the base point by `d`. -/
def transition (d y : E) : E := (1 - ⟪d, y⟫)⁻¹ • y

theorem transition_mem (hz : z ∈ interior Q) (hy : y ∈ polarSetAt Q x) :
    transition (z-x) y ∈ polarSetAt Q z := by
  rw [mem_polarSetAt_iff]
  intro a ha
  rw [transition, real_inner_smul_left, inv_mul_le_iff₀ (denom_pos hz hy), mul_one]
  have h := mem_polarSetAt_iff.mp hy a ha
  rw [show a - z = (a - x) - (z - x) by abel, inner_sub_right, real_inner_comm y (z-x)]
  exact sub_le_sub h le_rfl

theorem transition_inv (hp : 0 < 1 - ⟪d, y⟫) :
    transition (-d) (transition d y) = y := by
  unfold transition
  rw [inner_neg_left, real_inner_smul_right, smul_smul]
  have hi : 1 - -((1 - ⟪d, y⟫)⁻¹ * ⟪d, y⟫) = (1 - ⟪d, y⟫)⁻¹ := by
    field_simp
    ring
  rw [hi, inv_inv, mul_inv_cancel₀ hp.ne', one_smul]

private def jac (d y : E) : E →L[ℝ] E :=
  let r := (1 - ⟪d, y⟫)⁻¹
  r • (1 + (ContinuousLinearMap.toSpanSingleton ℝ (r • y)).comp (innerSL ℝ d))

private theorem hasFDerivAt_transition (hp : 0 < 1 - ⟪d, y⟫) :
    HasFDerivAt (transition d) (jac d y) y := by
  have h := (hasDerivAt_inv hp.ne').comp_hasFDerivAt y
    (((innerSL ℝ d).hasFDerivAt (x := y)).const_sub 1)
  convert h.smul (hasFDerivAt_id (𝕜 := ℝ) y) using 1
  · rfl
  ext a
  simp [jac, pow_two, smul_add, smul_smul, mul_assoc]
  module

variable [FiniteDimensional ℝ E]

private theorem det_jac (hp : 0 < 1 - ⟪d, y⟫) :
    (jac d y).det = (1 - ⟪d, y⟫)⁻¹ ^ (Module.finrank ℝ E + 1) := by
  let r := (1 - ⟪d, y⟫)⁻¹
  let a := (ContinuousLinearMap.toSpanSingleton ℝ (r • y)).toLinearMap
  let b := (innerSL ℝ d).toLinearMap
  have H := LinearMap.projectiveDet_id_add_comp a b
  rw [LinearMap.projectiveDet_eq_det_of_free, LinearMap.projectiveDet_eq_det_of_free] at H
  have h : 1 + b ∘ₗ a = r • (1 : ℝ →ₗ[ℝ] ℝ) := by
    ext
    simp [a, b, r, real_inner_smul_right]
    field_simp
    ring
  change LinearMap.det (r • (1 + a ∘ₗ b)) = r ^ (_ + 1)
  rw [LinearMap.det_smul, H, h, LinearMap.det_smul, pow_succ]
  simp

variable [MeasurableSpace E] [BorelSpace E]

/-- The volume at another interior point is an integral over the initial polar. -/
theorem volume_eq_integral (hx : x ∈ interior Q) (hz : z ∈ interior Q) :
    volume.real (polarSetAt Q z) =
      ∫ y in polarSetAt Q x, (1 - ⟪z - x, y⟫)⁻¹ ^ (Module.finrank ℝ E + 1) := by
  have him : transition (z - x) '' polarSetAt Q x = polarSetAt Q z := by
    refine Subset.antisymm (image_subset_iff.mpr (fun y hy => transition_mem hz hy)) ?_
    intro y hy
    refine ⟨_, transition_mem hx hy, ?_⟩
    simpa only [neg_sub] using transition_inv (denom_pos hx hy)
  have hi : InjOn (transition (z - x)) (polarSetAt Q x) :=
    (show LeftInvOn (transition (-(z-x))) (transition (z-x)) (polarSetAt Q x) from
      fun _ hy => transition_inv (denom_pos hz hy)).injOn
  have h := integral_image_eq_integral_abs_det_fderiv_smul (s := polarSetAt Q x)
    volume (isClosed_polarSet _).measurableSet
    (fun _ hy => (hasFDerivAt_transition (denom_pos hz hy)).hasFDerivWithinAt) hi
    (fun _ => (1:ℝ))
  rw [him, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  refine setIntegral_congr_fun (isClosed_polarSet _).measurableSet fun y hy => ?_
  rw [det_jac (denom_pos hz hy), abs_of_pos (pow_pos (inv_pos.mpr (denom_pos hz hy)) _),
    smul_eq_mul, mul_one]

end PolarVolume
