module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import ReasLib.Analysis.Seminorm.Separated

public section

noncomputable section

open scoped BigOperators

variable (n : ℕ)

/-- The canonical `ℓ₁` seminorm on `Fin n → ℝ`, obtained by pulling back the norm on
`WithLp 1 (Fin n → ℝ)` along `WithLp.toLp`. -/
abbrev simplexL1Seminorm : Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.comp (normSeminorm ℝ (WithLp 1 (Fin n → ℝ)))
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm.toLinearMap

/-- The coordinate `ℓ₁` seminorm is the norm of the same vector in `WithLp 1`. -/
private theorem simplexL1Seminorm_toLp (x : Fin n → ℝ) :
    simplexL1Seminorm n x = ‖WithLp.toLp (1 : ENNReal) x‖ :=
  rfl

/-- Applying the canonical `ℓ₁` seminorm to a function sums the absolute values of its
coordinates. -/
theorem simplexL1Seminorm_apply (x : Fin n → ℝ) :
    simplexL1Seminorm n x = ∑ i, ‖x i‖ := by
  rw [simplexL1Seminorm_toLp]
  exact PiLp.norm_eq_of_L1 (WithLp.toLp 1 x)

/-- The canonical `ℓ₁` seminorm on `Fin n → ℝ` is a norm. -/
instance simplexL1Seminorm_isNorm : Seminorm.IsNorm (simplexL1Seminorm n) :=
  Seminorm.IsNorm.comp_of_injective Seminorm.instIsNormNormSeminorm
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm.toLinearMap
    (WithLp.linearEquiv 1 ℝ (Fin n → ℝ)).symm.injective
