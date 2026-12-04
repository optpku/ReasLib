module

public import ReasLib.Analysis.Convex.Bifunction.CoordinateAdjoint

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
