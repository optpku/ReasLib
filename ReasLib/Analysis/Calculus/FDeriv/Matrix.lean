/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Matrices of Fréchet derivatives and forward differences

The Jacobian represents the real Fréchet derivative in chosen finite bases.
A forward-difference Jacobian uses a common step along the domain basis vectors.
Reconstructing a column of its error in the codomain basis gives the corresponding
directional difference quotient minus the derivative applied to that basis vector.

In standard Euclidean coordinates the Jacobian recovers the derivative as a
continuous linear map. The transposed Jacobian moves a codomain covector across
the Euclidean pairing, giving its evaluation on the derivative in a given direction.
-/

namespace EuclideanSpace

/-- The matrix of the total Fréchet derivative `fderiv ℝ F x` of a real Euclidean self-map
in the standard orthonormal basis. It is zero when `F` is not differentiable at `x`. -/
public noncomputable abbrev fderivMatrix {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm (fderiv ℝ F x)

end EuclideanSpace

universe u v

/-- The forward finite-difference Jacobian matrix with common scalar step `h`. -/
@[expose] public noncomputable def finiteDifferenceJacobianMatrix
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ}
    (e : Module.Basis (Fin n) ℝ X) (u : Module.Basis (Fin m) ℝ Y)
    (F : X → Y) (x : X) (h : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  u.toMatrix fun j ↦ h⁻¹ • (F (x + h • e j) - F x)

/-- The Jacobian matrix of `F` at `x` in the chosen bases `e` and `u`. -/
@[expose] public noncomputable def fderivMatrix
    {X : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n m : ℕ}
    (e : Module.Basis (Fin n) ℝ X) (u : Module.Basis (Fin m) ℝ Y)
    (F : X → Y) (x : X) : Matrix (Fin m) (Fin n) ℝ :=
  LinearMap.toMatrix e u (fderiv ℝ F x).toLinearMap

/-- Reconstructing the `j`-th column of the forward finite-difference Jacobian error in
the codomain basis `u` gives the intrinsic forward-difference error along `e j`. -/
public lemma finiteDifferenceJacobianErrorColumn_eq_directional
    {n m : ℕ}
    {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : Module.Basis (Fin n) ℝ X)
    (u : Module.Basis (Fin m) ℝ Y)
    (F : X → Y)
    (x : X)
    (h : ℝ)
    (j : Fin n) :
    u.equivFun.symm
        ((finiteDifferenceJacobianMatrix e u F x h - fderivMatrix e u F x).col j) =
      h⁻¹ • (F (x + h • e j) - F x) - fderiv ℝ F x (e j) := by
  apply u.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, map_sub]
  ext i
  simp [finiteDifferenceJacobianMatrix, fderivMatrix, Module.Basis.toMatrix_apply,
    LinearMap.toMatrix_apply, Matrix.sub_apply, Matrix.col_apply]

namespace EuclideanSpace

variable {n : ℕ}

/-- The matrix of the Fréchet derivative in the standard Euclidean basis acts
as the underlying linear map of the derivative. -/
public lemma toEuclideanLin_fderivMatrix_stdBasis
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (_root_.fderivMatrix (basisFun (Fin n) ℝ).toBasis (basisFun (Fin n) ℝ).toBasis F x) =
      (fderiv ℝ F x).toLinearMap := by
  -- Normalize the matrix Jacobian back to the orthonormal-basis linear map.
  simp [_root_.fderivMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- The matrix of the Fréchet derivative in the standard Euclidean basis corresponds
to the derivative under the continuous linear endomorphism equivalence. -/
public lemma toEuclideanCLM_fderivMatrix_stdBasis
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
        (_root_.fderivMatrix (basisFun (Fin n) ℝ).toBasis (basisFun (Fin n) ℝ).toBasis F x) =
      fderiv ℝ F x := by
  ext y i
  simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    congrArg (fun T => (T y).ofLp i) (toEuclideanLin_fderivMatrix_stdBasis F x)

end EuclideanSpace

section

variable {n m : ℕ}

/-- The transpose of the matrix of the total Fréchet derivative of `f` at `x`
in the standard Euclidean bases of the domain and codomain. -/
@[expose] public noncomputable def compositeNonsmoothJacobianTranspose
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  (fderivMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis f x).transpose

/-- The Jacobian transpose is the transpose of the matrix of `fderiv ℝ f x` in the
standard Euclidean bases. -/
public theorem compositeNonsmoothJacobianTranspose_eq
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    compositeNonsmoothJacobianTranspose f x =
      (LinearMap.toMatrix
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
          (fderiv ℝ f x).toLinearMap).transpose :=
  rfl

/-- Pairing the direction `d` with the transposed Jacobian applied to `lam` equals
the Riesz functional of `lam` evaluated on `fderiv ℝ f x d`. -/
public theorem compositeNonsmoothDirectionalValue_eq_subgradientEval_fderiv
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    inner ℝ d
      (WithLp.toLp 2 ((compositeNonsmoothJacobianTranspose f x).mulVec lam.ofLp)) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) lam) ((fderiv ℝ f x) d) := by
  let A : Matrix (Fin m) (Fin n) ℝ :=
    LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (fderiv ℝ f x).toLinearMap
  have hA_toEuclidean :
      Matrix.toEuclideanLin A = (fderiv ℝ f x).toLinearMap := by
    -- Recover the Fréchet derivative from its orthonormal-basis matrix.
    simpa [A, Matrix.toEuclideanLin_eq_toLin_orthonormal] using
      (Matrix.toLin_toMatrix
        (v₁ := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        (v₂ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
        ((fderiv ℝ f x).toLinearMap))
  have hAdj :
      LinearMap.adjoint (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin A.transpose := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)).symm
  calc
    inner ℝ d
        (WithLp.toLp 2 ((compositeNonsmoothJacobianTranspose f x).mulVec lam.ofLp))
      = inner ℝ d (Matrix.toEuclideanLin A.transpose lam) := by
          -- Express the transposed Jacobian as a Euclidean linear map.
          simp [A, compositeNonsmoothJacobianTranspose_eq, Matrix.toLpLin_apply]
    _ = inner ℝ (LinearMap.adjoint (Matrix.toEuclideanLin A) lam) d := by
          -- Commute the real inner product so the matrix adjoint theorem applies.
          simp [hAdj, real_inner_comm]
    _ = inner ℝ lam (Matrix.toEuclideanLin A d) := by
          -- Move the transpose action across the Euclidean inner product.
          simpa using
            (LinearMap.adjoint_inner_left (Matrix.toEuclideanLin A) d lam)
    _ = inner ℝ lam ((fderiv ℝ f x) d) := by
          -- Replace the Euclidean matrix action by the Fréchet derivative itself.
          simp [hA_toEuclidean]
    _ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) lam) ((fderiv ℝ f x) d) := by
          simp

end
