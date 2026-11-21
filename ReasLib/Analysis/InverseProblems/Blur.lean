module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public section

open MeasureTheory

noncomputable section

namespace Blur2D

/-- The continuous planar blur with a four-variable point spread function `k`,
integrated against the image `f` over the input plane at each output point. -/
@[expose] def operator
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ) : (ℝ × ℝ) → ℝ :=
  fun p ↦ ∫ q : ℝ × ℝ, k p q * f q

/-- At output point `p`, the planar blur integrates `k p q * f q` over input points `q`. -/
theorem operator_apply
    (k : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (f : (ℝ × ℝ) → ℝ)
    (p : ℝ × ℝ) :
    operator k f p = ∫ q : ℝ × ℝ, k p q * f q := rfl

/-- The pixel-integrated energy of a continuous-domain image `g` over a pixel region `Ω`,
computed against planar volume restricted to `Ω`. -/
@[expose] def pixelEnergy (Ω : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ) : ℝ :=
  ∫ p in Ω, g p

/-- The energy in `Ω` is the integral of the image `g` over that region. -/
theorem pixelEnergy_def (Ω : Set (ℝ × ℝ)) (g : (ℝ × ℝ) → ℝ) :
    pixelEnergy Ω g = ∫ p in Ω, g p := rfl

/-- The two-point translation-invariant kernel induced by a reduced point spread function `κ`
on planar displacements. -/
@[expose] def translationInvariantKernel (κ : (ℝ × ℝ) → ℝ) :
    (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
  fun p q ↦ κ (p - q)

/-- The induced kernel at output point `p` and input point `q` evaluates `κ` at `p - q`. -/
theorem translationInvariantKernel_apply
    (κ : (ℝ × ℝ) → ℝ)
    (p q : ℝ × ℝ) :
    translationInvariantKernel κ p q = κ (p - q) := rfl

/-- The planar blur induced by the reduced point spread function `κ` is the convolution of
the image `f` with `κ` against planar volume. -/
theorem operator_eq_convolution
    (κ f : (ℝ × ℝ) → ℝ) :
    operator (translationInvariantKernel κ) f =
      MeasureTheory.convolution f κ (ContinuousLinearMap.mul ℝ ℝ) MeasureSpace.volume := by
  funext p
  rw [operator_apply, MeasureTheory.convolution_def]
  apply MeasureTheory.integral_congr_ae
  exact Filter.Eventually.of_forall fun q => by
    change translationInvariantKernel κ p q * f q =
      ContinuousLinearMap.mul ℝ ℝ (f q) (κ (p - q))
    rw [translationInvariantKernel_apply, ContinuousLinearMap.mul_apply']
    exact mul_comm (κ (p - q)) (f q)

end Blur2D
