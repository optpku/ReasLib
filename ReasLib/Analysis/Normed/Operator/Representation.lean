/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Operator.Mul

/-! # Evaluation of continuous representations -/

public section

/-- Composition of operators in a representation agrees with the monoid action. -/
theorem MonoidHom.apply_apply_eq_mul {G 𝕜 X : Type*} [Monoid G] [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (ρ : G →* X →L[𝕜] X) (g h : G) (v : X) :
    ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul]; rfl

end
