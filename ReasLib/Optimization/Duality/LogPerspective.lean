module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [SMul ℝ E]

/-- The logarithmic perspective dual objective of `ψStar : Ω → ℝ` at an admissible pair
`(τ, v)` with `0 < τ` and `τ⁻¹ • v ∈ Ω` is the sum of the logarithmic term
`-1 - Real.log τ` and the perspective term `τ * ψStar ⟨τ⁻¹ • v, hmem⟩`. -/
def log_perspective_dual_objective
    {Ω : Set E} (ψStar : Ω → ℝ) :
    {w : ℝ × E // 0 < w.1 ∧ w.1⁻¹ • w.2 ∈ Ω} → ℝ
  | ⟨(τ, v), ⟨_, hmem⟩⟩ => -1 - Real.log τ + τ * ψStar ⟨τ⁻¹ • v, hmem⟩

/-- Evaluating the logarithmic perspective dual objective at `(τ, v)` with `0 < τ`
and `hmem : τ⁻¹ • v ∈ Ω` gives `-1 - Real.log τ + τ * ψStar ⟨τ⁻¹ • v, hmem⟩`. -/
@[simp] theorem log_perspective_dual_objective_apply
    {Ω : Set E} (ψStar : Ω → ℝ) (τ : ℝ) (v : E)
    (hτ : 0 < τ) (hmem : τ⁻¹ • v ∈ Ω) :
    log_perspective_dual_objective ψStar ⟨(τ, v), ⟨hτ, hmem⟩⟩ =
      -1 - Real.log τ + τ * ψStar ⟨τ⁻¹ • v, hmem⟩ :=
  rfl
