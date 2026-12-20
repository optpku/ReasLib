/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Strict positivity of a real integral under a nonzero measure -/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ] {f : α → ℝ}

/-- Almost everywhere positivity suffices even if the measure is infinite. -/
theorem Integrable.integral_pos_of_ae (hf : Integrable f μ) (h : ∀ᵐ x ∂μ, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  have h₀ : 0 ≤ᵐ[μ] f := h.mono fun _ hx => hx.le
  refine (integral_nonneg_of_ae h₀).lt_of_ne fun he => ?_
  obtain ⟨x, hx, hz⟩ := (h.and ((integral_eq_zero_iff_of_nonneg_ae h₀ hf).mp he.symm)).exists
  exact hx.ne' hz

theorem Integrable.integral_pos_of_forall (hf : Integrable f μ) (h : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ :=
  hf.integral_pos_of_ae (.of_forall h)

end MeasureTheory
