/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.Frobenius

/-!
# Unitary invariance of the Frobenius norm

Left multiplication by a unitary matrix preserves the Frobenius norm of a finite
rectangular matrix over an `RCLike` field.
-/

open scoped Matrix Matrix.Norms.Frobenius

universe u v w

#check (@_root_.Matrix.frobenius_norm_mul_eq_of_unitary :
  ∀ {n : Type u} {m : Type v} {𝕜 : Type w}
    [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
    (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n m 𝕜),
    ‖(U : Matrix n n 𝕜) * A‖ = ‖A‖)

/- vogel | Chap05.Exercise_5_15 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_15
Exercise 5.15. If `U` is a unitary matrix, then left multiplication by `U`
preserves the Frobenius norm: `‖U * A‖ = ‖A‖`. -/
#check (@_root_.Matrix.frobenius_norm_mul_eq_of_mem_unitary :
  ∀ {n : Type u} {m : Type v} {𝕜 : Type w}
    [Fintype n] [DecidableEq n] [Fintype m] [RCLike 𝕜]
    {U : Matrix n n 𝕜} (hU : U ∈ Matrix.unitaryGroup n 𝕜) (A : Matrix n m 𝕜),
    ‖U * A‖ = ‖A‖)
