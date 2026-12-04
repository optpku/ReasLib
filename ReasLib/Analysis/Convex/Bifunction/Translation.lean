module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Dual

@[expose] public section

namespace Bifunction

/-- Translate the parameter of a bifunction by `u` and subtract the linear functional
`ℓ` from its objective. -/
noncomputable def translateTilt {U X : Type*} [Add U] [AddCommMonoid X] [Module ℝ X]
    (F : U → X → EReal) (u : U) (ℓ : X →ₗ[ℝ] ℝ) (v : U) (y : X) : EReal :=
  F (u + v) y - ℓ y

/-- The zero section of a translated and tilted bifunction is the tilted objective at
the translation parameter. -/
@[simp] theorem translateTilt_zero {U X : Type*} [AddZeroClass U] [AddCommMonoid X]
    [Module ℝ X] (F : U → X → EReal) (u : U) (ℓ : X →ₗ[ℝ] ℝ) :
    translateTilt F u ℓ 0 = fun y => F u y - ℓ y := by
  funext y
  simp only [translateTilt, add_zero]

end Bifunction

open scoped Matrix

/-- Translate the first coordinate argument by `u` and tilt the second by the
dot product with `xStar`. -/
noncomputable def translatedTiltedBifunction {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (u : Fin m → ℝ) (xStar : Fin n → ℝ) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  Bifunction.translateTilt F u ((dotProductBilin ℝ ℝ).flip xStar)
