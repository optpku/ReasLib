/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Star
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Bilinear forms of positive definite matrices

For a real positive definite matrix `G`, the associated coordinate bilinear form
`G.toBilin'` is strictly positive on the pair `(x, x)` whenever `x` is nonzero.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 4.
-/

public section

namespace Matrix.PosDef

/-- The bilinear form of a real positive definite matrix is strictly positive on a nonzero
vector paired with itself. -/
theorem toBilin'_apply_self_pos {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.PosDef) {x : n → ℝ} (hx : x ≠ 0) :
    0 < G.toBilin' x x := by
  simpa only [Matrix.toBilin'_apply', star_trivial] using hG.dotProduct_mulVec_pos hx

end Matrix.PosDef
