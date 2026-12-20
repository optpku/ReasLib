/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.LogNorm
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Real gradients of holomorphic functions

The gradient of log ‖f‖, viewed as a vector in the plane, is the
complex conjugate of the logarithmic derivative of f.
-/

public section

open InnerProductSpace
open scoped ComplexConjugate

namespace Complex

theorem gradient_re_eq_conj_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    gradient (fun y => (f y).re) z = conj (deriv f z) := by
  have hd := Complex.reCLM.hasFDerivAt.comp z hf.hasDerivAt.complexToReal_fderiv
  have hmap : Complex.reCLM.comp (deriv f z • (1 : ℂ →L[ℝ] ℂ)) =
      toDual ℝ ℂ (conj (deriv f z)) := by
    ext v
    simp [toDual_apply_apply, Complex.inner, mul_comm]
  rw [hmap] at hd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient

theorem norm_gradient_re_eq_norm_deriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    ‖gradient (fun y => (f y).re) z‖ = ‖deriv f z‖ := by
  rw [gradient_re_eq_conj_deriv hf, Complex.norm_conj]

theorem gradient_log_norm_eq_conj_logDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    gradient (fun y => Real.log ‖f y‖) z =
      conj (logDeriv f z) := by
  have hd := (hasStrictFDerivAt_log_norm hz).hasFDerivAt.comp z hf.hasDerivAt.complexToReal_fderiv
  have hmap : ((‖f z‖ ^ 2)⁻¹ • innerSL ℝ (f z)).comp
        (deriv f z • (1 : ℂ →L[ℝ] ℂ)) =
      toDual ℝ ℂ (((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z)) := by
    ext v
    change ((‖f z‖ ^ 2)⁻¹ : ℝ) * inner ℝ (f z) (deriv f z * v) =
      inner ℝ (((‖f z‖ ^ 2)⁻¹ : ℝ) • (conj (deriv f z) * f z)) v
    rw [real_inner_smul_left]
    congr 1
    simp [Complex.inner, mul_comm, mul_assoc]
  rw [hmap] at hd
  erw [(hasGradientAt_iff_hasFDerivAt.mpr hd).gradient, logDeriv_apply, map_div₀,
    Complex.real_smul, ofReal_inv, ← normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  have hc : conj (f z) ≠ 0 := star_ne_zero.mpr hz
  field_simp

theorem norm_gradient_log_norm {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ≠ 0) :
    ‖gradient (fun y ↦ Real.log ‖f y‖) z‖ = ‖logDeriv f z‖ := by
  rw [gradient_log_norm_eq_conj_logDeriv hf hz, norm_conj]

end Complex
