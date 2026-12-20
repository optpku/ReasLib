/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.PosDef
public import ReasLib.Analysis.Matrix.DualNorm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Gradients for a positive-definite matrix pairing

A positive-definite real matrix `Q` defines an inner product on finite coordinate vectors.
`Matrix.HasQGradientAt` expresses the Fréchet derivative as pairing with a gradient in
this inner product. If the derivative is represented by `D` in the standard dot product,
then the gradient for the new pairing is `Q⁻¹` applied to `D`. The totalized
`Matrix.qGradient` uses the same inverse matrix on the standard coordinate gradient.
-/

@[expose] public section

open Matrix
open scoped Gradient Matrix

noncomputable section

variable {m : ℕ}

namespace Matrix

/-- A function has `Q`-gradient `g` at `x` when its Fréchet derivative is the
linear functional given by the `Q`-induced pairing with `g`. -/
abbrev HasQGradientAt (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef)
    (f : (Fin m → ℝ) → ℝ) (g x : Fin m → ℝ) : Prop :=
  HasFDerivAt f
    (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ (Q.transpose.mulVec g))) x

/-- The totalized `Q`-gradient is obtained by applying `Q⁻¹` to the standard
coordinate gradient. -/
noncomputable abbrev qGradient (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef)
    (f : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : Fin m → ℝ :=
  Q⁻¹ |>.mulVec (fun i => fderiv ℝ f x (Pi.single i 1))

private lemma qGradient_inv_mulVec_transpose
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ : Q.PosDef) (D : Fin m → ℝ) :
    Q.transpose.mulVec ((Q⁻¹).mulVec D) = D := by
  have htranspose : Q.transpose = Q := by
    ext i j
    have hh := congrArg (fun M => M i j) hQ.isHermitian.eq
    simpa [Matrix.conjTranspose] using hh
  have hinv : Q.transpose * Q⁻¹ = 1 := by
    rw [htranspose]
    exact Matrix.mul_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit)
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

end Matrix

/-- A Euclidean Fréchet derivative represented by `D` is represented in the
`H`-induced inner product by `(H⁻¹).mulVec D`. -/
theorem hasGradientAt_inv_mulVec_of_posDef_matrix_inner
    (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)
    {f : (Fin m → ℝ) → ℝ} {x D : Fin m → ℝ}
    (hD : HasFDerivAt f (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ D)) x) :
    H.HasQGradientAt hH f ((H⁻¹).mulVec D) x := by
  rw [Matrix.HasQGradientAt]
  rw [Matrix.qGradient_inv_mulVec_transpose H hH D]
  exact hD

/-- If the Euclidean derivative of `f` at `x` is represented by `D`, its
gradient for the positive-definite matrix inner product induced by `H` is
`(H⁻¹).mulVec D`. -/
theorem gradient_eq_inv_mulVec_of_posDef_matrix_inner
    (H : Matrix (Fin m) (Fin m) ℝ) (hH : H.PosDef)
    {f : (Fin m → ℝ) → ℝ} {x D : Fin m → ℝ}
    (hD : HasFDerivAt f (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ D)) x) :
    H.qGradient hH f x = (H⁻¹).mulVec D := by
  rw [Matrix.qGradient]
  have hf : fderiv ℝ f x = LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ D) := hD.fderiv
  apply congrArg (fun v => (H⁻¹).mulVec v)
  funext i
  simp [hf]

end
