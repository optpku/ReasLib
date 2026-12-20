/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.Disc.Reflection
public import ReasLib.Analysis.InnerProductSpace.LogNorm
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Neumann logarithmic kernel of a disk

Reflection in the boundary circle gives the image term. Along the
dilation t ↦ t z through a boundary point, the two logarithmic
derivatives add to one, independently of the radius.
-/

@[expose] public section
noncomputable section

open InnerProductSpace ComplexConjugate
open scoped ContDiff

namespace Complex.Disc

variable {R : ℝ} {a z : ℂ}

/-- The logarithmic potential of the reflected factor. -/
def imageLogKernel (R : ℝ) (a z : ℂ) : ℝ := Real.log ‖reflected R a z‖

/-- The singularity at a and its reflection in the circle. -/
def neumannLogKernel (R : ℝ) (a z : ℂ) : ℝ := Real.log ‖z - a‖ + imageLogKernel R a z

theorem contDiffOn_imageLogKernel (hR : 0 < R) :
    ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ imageLogKernel R q.1 q.2)
      {q | ‖q.1‖ * ‖q.2‖ < R ^ 2} := by
  have hd : ContDiff ℝ ∞ (fun q : ℂ × ℂ ↦ reflected R q.1 q.2) := by
    simp only [reflected, div_eq_mul_inv]
    exact contDiff_const.sub ((contDiff_snd.mul
      (Complex.conjCLE.contDiff.comp contDiff_fst)).mul contDiff_const)
  have hn (q : ℂ × ℂ) (h : ‖q.1‖ * ‖q.2‖ < R ^ 2) : reflected R q.1 q.2 ≠ 0 :=
    ne_zero_of_re_pos (reflected_re_pos hR h)
  exact (hd.contDiffOn.norm ℝ hn).log (fun q h ↦ norm_ne_zero_iff.mpr (hn q h))

theorem contDiffAt_imageLogKernel (hR : 0 < R) (h : ‖a‖ * ‖z‖ < R ^ 2) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ ↦ imageLogKernel R q.1 q.2) (a, z) :=
  (contDiffOn_imageLogKernel hR (a, z) h).contDiffAt
    ((isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const).mem_nhds h)

theorem harmonicAt_imageLogKernel (hR : 0 < R) (h : ‖a‖ * ‖z‖ < R ^ 2) :
    HarmonicAt (imageLogKernel R a) z := by
  apply AnalyticAt.harmonicAt_log_norm
  · unfold reflected
    fun_prop
  · exact ne_zero_of_re_pos (reflected_re_pos hR h)

theorem hasDerivAt_neumannLogKernel_radial (ha : ‖a‖ < R) (hz : ‖z‖ = R) :
    HasDerivAt (fun t : ℝ ↦ neumannLogKernel R a (t • z)) 1 1 := by
  have hR := (norm_nonneg _).trans_lt ha
  have hza : z ≠ a := fun h ↦ (ha.trans_eq hz.symm).ne (congrArg norm h.symm)
  have hr : HasDerivAt (fun t : ℂ ↦ t * z) z ((1 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id' ((1 : ℝ) : ℂ)).mul_const z
  have harg := (hasDerivAt_reflected R a (((1 : ℝ) : ℂ) * z)).comp ((1 : ℝ) : ℂ) hr
  have h₁ := (hr.sub_const a).comp_ofReal.log_norm_complex (by simpa using sub_ne_zero.mpr hza)
  have h₂ := harg.comp_ofReal.log_norm_complex (by
    simpa using reflected_ne_zero ha hz.le)
  have he := radial_logDeriv_reflected hR hz hza
  rw [logDeriv_apply, (hasDerivAt_reflected ..).deriv, div_mul_eq_mul_div] at he
  have hsum := h₁.add h₂
  simp only [Function.comp_apply, ofReal_one, one_mul] at hsum
  rw [he] at hsum
  simpa only [neumannLogKernel, imageLogKernel, Function.comp_apply, real_smul, ofReal_one,
    one_mul] using! hsum

end Complex.Disc
