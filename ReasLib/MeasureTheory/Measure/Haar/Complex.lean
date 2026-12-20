/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Haar.LinearEquiv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Tactic.Positivity

/-! # Complex linear changes of variables for Haar integrals -/

public section

open MeasureTheory Matrix Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real Jacobian of a complex matrix is the squared norm of its determinant. -/
lemma Matrix.abs_det_restrictScalars_toLin' (u : Matrix ι ι ℂ) :
    |LinearMap.det (u.toLin'.restrictScalars ℝ)| = ‖u.det‖ ^ 2 := by
  simp [LinearMap.det_restrictScalars, Algebra.norm_complex_eq, normSq_eq_norm_sq]

namespace MeasureTheory.Measure

variable {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]

lemma map_mulVec_haar {u : Matrix ι ι ℂ} (h : det u ≠ 0) :
    μ.map (u *ᵥ ·) = (ENNReal.ofReal (‖u.det‖ ^ 2))⁻¹ • μ := by
  let e := (LinearEquiv.ofInjectiveEndo (u.toLin'.restrictScalars ℝ)
    (mulVec_injective_of_det_ne_zero h)).toContinuousLinearEquiv
  have he := μ.map_continuousLinearEquiv_addHaar e
  erw [u.abs_det_restrictScalars_toLin', ENNReal.ofReal_inv_of_pos (by positivity)] at he
  exact he

/-- Linear change of variables on ℂ^ι for an arbitrary nonnegative integrand. -/
lemma lintegral_eq_det_mul_comp_mulVec (μ : Measure (ι → ℂ)) [μ.IsAddHaarMeasure]
    (u : Matrix ι ι ℂ) (h : u.det ≠ 0) (g : (ι → ℂ) → _) :
    (∫⁻ y, g y ∂μ) = ENNReal.ofReal (‖u.det‖ ^ 2) * ∫⁻ y, g (u *ᵥ y) ∂μ := by
  let e := (LinearEquiv.ofInjectiveEndo (u.toLin'.restrictScalars ℝ)
    (mulVec_injective_of_det_ne_zero h)).toContinuousLinearEquiv
  have he := μ.lintegral_eq_det_mul_comp_continuousLinearEquiv e g
  erw [u.abs_det_restrictScalars_toLin'] at he
  exact he

end MeasureTheory.Measure

end
