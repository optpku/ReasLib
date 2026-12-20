/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint

/-!
# Signed inverse adjoints of coordinate bifunctions

For an extended-real bifunction on two real coordinate spaces, `Bifunction.inverseAdjoint`
takes the Fenchel conjugate of the bifunction viewed as a function on a single coordinate
space. It evaluates that conjugate at the concatenated dual vector `(-uStar, xStar)`.
The evaluation lemma exposes the sign convention on the first dual block.
-/

@[expose] public section

open scoped Matrix

namespace Bifunction

/-- The signed inverse adjoint of a coordinate bifunction evaluates the Fenchel conjugate of
its packed graph at the dual vector `(-uStar, xStar)`. -/
noncomputable def inverseAdjoint {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    (Fin m → ℝ) → (Fin n → ℝ) → EReal :=
  fun uStar xStar ↦
    ERealConvex.fenchelConjugate (bifunctionGraphFunction F) (Fin.append (-uStar) xStar)

/-- Evaluation of the signed inverse adjoint is conjugacy of the packed graph with the first
dual block negated. -/
theorem inverseAdjoint_apply {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) (uStar : Fin m → ℝ) (xStar : Fin n → ℝ) :
    inverseAdjoint F uStar xStar =
      ERealConvex.fenchelConjugate (bifunctionGraphFunction F) (Fin.append (-uStar) xStar) :=
  rfl

end Bifunction
