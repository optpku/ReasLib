module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace MeasureTheory.L2

open scoped MeasureTheory InnerProductSpace

/-- The square of the norm of a complex-valued L² function equals the integral
of its pointwise squared norm. -/
theorem norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (g : MeasureTheory.Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have hinner :=
    congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) g g)
  rw [← integral_re] at hinner
  · simpa only [← norm_sq_eq_re_inner] using hinner
  · exact MeasureTheory.L2.integrable_inner g g

/-- The canonical inner product of two real-valued L² functions is the integral of
their pointwise product. -/
theorem inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α →₂[μ] ℝ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [RCLike.inner_apply', RCLike.conj_to_real]

/-- Over any measure `μ`, the norm of a real-valued L² function is the square root
of the integral of its pointwise square. -/
theorem norm_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α →₂[μ] ℝ) : ‖f‖ = Real.sqrt (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
  rw [norm_eq_sqrt_real_inner f, inner_eq_integral_mul f f]
  simp only [pow_two]

/-- For a positive endpoint `T` and a real inner product space `H`, the canonical inner
product on `L²([0, T]; H)` is the Lebesgue integral over `[0, T]` of the pointwise
inner product. -/
theorem inner_eq_integral_Icc_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (_hT : 0 < T) (x y : ℝ →₂[volume.restrict (Set.Icc 0 T)] H) :
    ⟪x, y⟫_ℝ = ∫ t in Set.Icc 0 T, ⟪x t, y t⟫_ℝ ∂volume := by
  exact inner_def (𝕜 := ℝ) x y

end MeasureTheory.L2

end
