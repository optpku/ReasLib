module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.PosDef

public section

namespace Matrix.PosDef

/-- The bilinear form of a real positive definite matrix is strictly positive on a nonzero
vector paired with itself. -/
theorem toBilin'_apply_self_pos {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < G.toBilin' x x := by
  simpa only [Matrix.toBilin'_apply', star_trivial] using hG.dotProduct_mulVec_pos hx

end Matrix.PosDef
