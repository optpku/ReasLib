module

public import Mathlib.Analysis.SpecificLimits.Basic

public section

open Filter
open scoped Topology

namespace ParameterChoice

/-- A regularization parameter sequence `α` is in the vanishing regime for the
data-error sequence `δ` when both `α n` and `δ n ^ 2 / α n` tend to zero as
`n` tends to infinity. -/
structure VanishingRegime (α δ : ℕ → ℝ) : Prop where
  /-- The regularization parameter sequence `α` tends to `0` along `Filter.atTop`. -/
  tendstoAlpha : Tendsto α atTop (𝓝 0)
  /-- The ratio `δ n ^ 2 / α n` tends to `0` along `Filter.atTop`. -/
  tendstoErrorSqDivAlpha : Tendsto (fun n ↦ δ n ^ 2 / α n) atTop (𝓝 0)

namespace VanishingRegime

set_option linter.defProp false in
/-- Construct a vanishing regime from the limits of the parameter sequence `α`
and the normalized squared data error `δ n ^ 2 / α n`. -/
def ofTendsto {α δ : ℕ → ℝ}
    (hα : Tendsto α atTop (𝓝 0))
    (hδα : Tendsto (fun n ↦ δ n ^ 2 / α n) atTop (𝓝 0)) :
    VanishingRegime α δ :=
  { tendstoAlpha := hα
    tendstoErrorSqDivAlpha := hδα }

/-- The vanishing regime is equivalent to convergence to zero of both the
regularization parameter `α n` and the ratio `δ n ^ 2 / α n` along `atTop`. -/
theorem iff {α δ : ℕ → ℝ} :
    VanishingRegime α δ ↔
      Tendsto α atTop (𝓝 0) ∧ Tendsto (fun n ↦ δ n ^ 2 / α n) atTop (𝓝 0) := by
  constructor
  · intro h
    exact ⟨h.tendstoAlpha, h.tendstoErrorSqDivAlpha⟩
  · rintro ⟨hα, hδα⟩
    exact ofTendsto hα hδα

end VanishingRegime

end ParameterChoice
