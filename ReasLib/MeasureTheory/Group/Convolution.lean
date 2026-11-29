module

public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Group.Convolution

public section

namespace MeasureTheory

open scoped ENNReal

/-- On an additive commutative group, the additive convolution of two `ENNReal`-valued
functions at `x` is the lower integral of `y ↦ f y * g (x - y)` with respect to `μ`. -/
theorem lconvolution_apply_sub {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (μ : Measure G) (f g : G → ENNReal) (x : G) :
    (f ⋆ₗ[μ] g) x = ∫⁻ y, f y * g (x - y) ∂μ := by
  rw [lconvolution_def]
  simp only [sub_eq_add_neg, add_comm x]

namespace Measure

/-- With measurable addition and an s-finite inner measure `ν`, the additive convolution
assigns a measurable set `s` the iterated lower integral of its unit indicator at `u + v`,
integrating first against `ν` and then against `μ`. -/
theorem conv_apply_eq_lintegral_indicator {M : Type*} [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : Measure M) [SFinite ν] (s : Set M) (hs : MeasurableSet s) :
    (μ ∗ ν) s = ∫⁻ u, ∫⁻ v, s.indicator (fun _ ↦ (1 : ENNReal)) (u + v) ∂ν ∂μ := by
  let φ : M → ENNReal := s.indicator (fun _ ↦ (1 : ENNReal))
  calc
    (μ ∗ ν) s = ∫⁻ z, φ z ∂(μ ∗ ν) := (lintegral_indicator_one hs).symm
    _ = ∫⁻ u, ∫⁻ v, φ (u + v) ∂ν ∂μ :=
      lintegral_conv (measurable_const.indicator hs)

end Measure

end MeasureTheory
