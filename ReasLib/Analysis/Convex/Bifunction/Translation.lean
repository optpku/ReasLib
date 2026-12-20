/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Translation and tilting of bifunctions

Translating a bifunction shifts its parameter, while tilting subtracts a
real linear functional of the objective variable. The section at the new
parameter origin is the tilted original section at the translation point.
The coordinate form uses the dot product to represent the linear tilt.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 33.
-/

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
