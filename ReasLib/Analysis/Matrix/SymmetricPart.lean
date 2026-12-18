/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Matrix.QuadraticAffine
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.Ring

/-! # The symmetric part of a real matrix in a quadratic objective

Bounds on the quadratic form, the objective and its gradient are
independent of the skew-symmetric part of the matrix.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace Matrix

variable {ι : Type*}

/-- The unique real symmetric representative of the quadratic form. -/
def symmetricPart (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1/2 : ℝ) • (B+B.transpose)

theorem symmetricPart_isSymm (B : Matrix ι ι ℝ) : B.symmetricPart.IsSymm := by
  simp only [IsSymm, symmetricPart, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem IsSymm.symmetricPart_eq {B : Matrix ι ι ℝ} (h : B.IsSymm) : B.symmetricPart = B := by
  ext i j
  simp only [symmetricPart, h.eq, smul_apply, add_apply, smul_eq_mul]
  ring

variable [Fintype ι] (B : Matrix ι ι ℝ)

theorem dotProduct_symmetricPart_mulVec (v : ι → ℝ) :
    dotProduct v (B.symmetricPart.mulVec v) = dotProduct v (B.mulVec v) := by
  rw [symmetricPart, smul_mulVec, add_mulVec, dotProduct_smul,
    dotProduct_add, mulVec_transpose, dotProduct_comm v (v ᵥ* B), ← dotProduct_mulVec]
  simp only [smul_eq_mul]
  ring

variable [DecidableEq ι]

theorem inner_symmetricPart_self (x : EuclideanSpace ℝ ι) :
    ⟪B.symmetricPart.toEuclideanLin x,x⟫ = ⟪B.toEuclideanLin x,x⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, toEuclideanLin,
    toLpLin_apply, dotProduct_symmetricPart_mulVec]

theorem quadraticObjective_symmetricPart (b : EuclideanSpace ℝ ι) (c : ℝ) :
    quadraticObjective B.symmetricPart b c = quadraticObjective B b c := by
  funext x
  simp only [quadraticObjective_apply, toEuclideanLin, toLpLin_apply,
    WithLp.ofLp_toLp, dotProduct_symmetricPart_mulVec]

/-- The actual gradient for arbitrary real matrices. -/
theorem hasGradientAt_quadraticObjective_symmetricPart
    (b : EuclideanSpace ℝ ι) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadraticObjective B b c) (B.symmetricPart.toEuclideanLin x+b) x := by
  rw [← B.quadraticObjective_symmetricPart]
  exact hasGradientAt_quadraticObjective _ b c B.symmetricPart_isSymm x

end Matrix
