module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.Subdifferential.Inequality

@[expose] public section

open scoped Matrix

/-- Concave affine supporting slopes, expressed in Euclidean coordinates. -/
def concaveSubdifferentialAt {n : ℕ} (g : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {xStar | dotProductEquiv ℝ (Fin n) (-xStar) ∈ subgradientInequalitySet (fun z => -g z) x}
