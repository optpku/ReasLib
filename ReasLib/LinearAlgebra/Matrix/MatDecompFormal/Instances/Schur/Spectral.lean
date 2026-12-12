/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Basis
import ReasLib.Analysis.Matrix.OrthonormalBasis
import ReasLib.LinearAlgebra.Basis.Extension
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Schur.Strategy

/-!
# Algebraic Schur Spectral Step

This file discharges the algebraic one-step Schur oracle.  The first layer is
the field-theoretic eigenvector existence statement over an algebraically closed
field. The remaining layer is arbitrary basis completion with the eigenvector
placed at the distinguished head index, not orthonormal basis completion.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open InnerProductSpace
open MatDecompFormal.Framework

/--
Matrix-level eigenvector data for the Schur head step.

The vector is nonzero and satisfies `A *ᵥ v = eigenvalue • v`.
-/
structure SchurEigenvectorData
    (K ι : Type*) [Field K] [Fintype ι]
    (A : Matrix ι ι K) where
  eigenvalue : K
  vector : ι → K
  vector_ne_zero : vector ≠ 0
  eigen_eq : A *ᵥ vector = eigenvalue • vector

/--
Every square matrix on a nonempty finite index type over an algebraically closed
field has a nonzero eigenvector.
-/
noncomputable def schurEigenvectorData
    {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι K) :
    SchurEigenvectorData K ι A := by
  classical
  let hμ_exists :
      ∃ μ : K, Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
    Module.End.exists_eigenvalue
      (V := ι → K)
      (Matrix.toLin' A)
  let μ : K := Classical.choose hμ_exists
  have hμ : Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
    Classical.choose_spec hμ_exists
  let hv_exists := hμ.exists_hasEigenvector
  let v : ι → K := Classical.choose hv_exists
  have hv : Module.End.HasEigenvector (Matrix.toLin' A) μ v :=
    Classical.choose_spec hv_exists
  exact
    { eigenvalue := μ
      vector := v
      vector_ne_zero := hv.2
      eigen_eq := by
        simpa [Matrix.toLin'_apply] using hv.apply_eq_smul }

/--
Matrix-level head-column data sufficient for the Schur one-step oracle.

`P A` is an invertible change-of-basis matrix whose head column is an
eigenvector of `A`.
-/
structure SchurHeadColumnData
    (K ι : Type*) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  P : Matrix ι ι K → Matrix ι ι K
  eigenvalue : Matrix ι ι K → K
  invertible_P : ∀ A, InvertibleMatrix (P A)
  head_col_eigen :
    ∀ A,
      A *ᵥ ((P A) *ᵥ (Pi.single (headElem (α := ι)) (1 : K))) =
        eigenvalue A • ((P A) *ᵥ (Pi.single (headElem (α := ι)) (1 : K)))

/--
Concrete head-column data over an algebraically closed field. The head column is
obtained by extending a nonzero eigenvector to a basis.
-/
noncomputable def SchurHeadColumnData.ofIsAlgClosed
    (K ι : Type u) [Field K] [IsAlgClosed K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    SchurHeadColumnData K ι := by
  let eigenpair := schurEigenvectorData (K := K) (ι := ι)
  let basis := fun A =>
    Module.Basis.withVectorAt (Module.finrank_fintype_fun_eq_card K).symm
      (headElem (α := ι)) (eigenpair A).vector (eigenpair A).vector_ne_zero
  refine
    { P := fun A => (Pi.basisFun K ι).toMatrix (basis A).1
      eigenvalue := fun A => (eigenpair A).eigenvalue
      invertible_P := fun A =>
        @isUnit_of_invertible _ _ _ (Module.Basis.invertibleToMatrix (Pi.basisFun K ι) (basis A).1)
      head_col_eigen := ?_ }
  intro A
  let b := (basis A).1
  have hcol : (Pi.basisFun K ι).toMatrix b *ᵥ Pi.single (headElem (α := ι)) (1 : K) =
      (eigenpair A).vector := by
    calc
      _ = ((Pi.basisFun K ι).repr (b (headElem (α := ι))) : ι → K) := by
        simpa only [Module.Basis.repr_self, Finsupp.single_eq_pi_single] using
          Module.Basis.toMatrix_mulVec_repr b (Pi.basisFun K ι) (b (headElem (α := ι)))
      _ = b (headElem (α := ι)) :=
        funext (Pi.basisFun_repr K ι (b (headElem (α := ι))))
      _ = (eigenpair A).vector := (basis A).2
  change A *ᵥ ((Pi.basisFun K ι).toMatrix b *ᵥ Pi.single (headElem (α := ι)) (1 : K)) =
    (eigenpair A).eigenvalue •
      ((Pi.basisFun K ι).toMatrix b *ᵥ Pi.single (headElem (α := ι)) (1 : K))
  rw [hcol]
  exact (eigenpair A).eigen_eq

/--
If an invertible change-of-basis matrix has an eigenvector as its head column,
then the corresponding similarity is Schur-ready: the lower-left head-tail block
vanishes.
-/
lemma schurDescentReady_of_head_col_eigen
    {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A P : Matrix ι ι K} {μ : K}
    (hP : InvertibleMatrix P)
    (hEig :
      A *ᵥ (P *ᵥ (Pi.single (headElem (α := ι)) (1 : K))) =
        μ • (P *ᵥ (Pi.single (headElem (α := ι)) (1 : K)))) :
    SchurDescentReady K ι (P⁻¹ * A * P) := by
  classical
  let ehead : ι → K := Pi.single (headElem (α := ι)) (1 : K)
  have hvec : (P⁻¹ * A * P) *ᵥ ehead = μ • ehead := by
    calc
      (P⁻¹ * A * P) *ᵥ ehead = P⁻¹ *ᵥ (A *ᵥ (P *ᵥ ehead)) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = P⁻¹ *ᵥ (μ • (P *ᵥ ehead)) := by
        rw [hEig]
      _ = μ • (P⁻¹ *ᵥ (P *ᵥ ehead)) := by
        rw [Matrix.mulVec_smul]
      _ = μ • ((P⁻¹ * P) *ᵥ ehead) := by
        rw [Matrix.mulVec_mulVec]
      _ = μ • ehead := by
        rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mulVec]
  dsimp [SchurDescentReady]
  ext i j
  cases j
  have hi : (i : ι) ≠ headElem (α := ι) := i.property
  have hentry := congrFun hvec (i : ι)
  simpa [ehead, Matrix.mulVec_single_one, Pi.single_eq_of_ne hi] using! hentry

/--
Convert head-column eigenvector data into the exact one-step oracle expected by
the square descent strategy.
-/
noncomputable def schurStepOracleOfHeadColumnData
    {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (data : SchurHeadColumnData K ι) :
    SchurStepOracle K ι where
  P := data.P
  invertible_P := data.invertible_P
  ready := fun A =>
    schurDescentReady_of_head_col_eigen
      (data.invertible_P A)
      (data.head_col_eigen A)

/-- One-step Schur oracle obtained from eigenvectors over an algebraically closed field. -/
noncomputable def schur_step_oracle_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      SchurStepOracle K ι :=
  fun {ι} _ _ _ _ =>
    schurStepOracleOfHeadColumnData (SchurHeadColumnData.ofIsAlgClosed K ι)

/-!
## Concrete unitary Schur step

For the complex unitary Schur theorem, the same head-column argument is driven
by an orthonormal basis: choose a nonzero complex eigenvector, normalize it,
extend it to an orthonormal basis with the normalized eigenvector at the head
index, and use the basis matrix as the unitary one-step similarity.
-/

/-- A Schur eigenvector as a vector in complex Euclidean space. -/
private noncomputable def unitarySchurEigenvectorVec
    {ι : Type u} [Fintype ι] {A : Matrix ι ι ℂ}
    (data : SchurEigenvectorData ℂ ι A) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 data.vector

/-- Normalized eigenvector used as the head column of the unitary Schur step. -/
private noncomputable def normalizedUnitarySchurEigenvector
    {ι : Type u} [Fintype ι] {A : Matrix ι ι ℂ}
    (data : SchurEigenvectorData ℂ ι A) :
    EuclideanSpace ℂ ι :=
  ((‖unitarySchurEigenvectorVec data‖ : ℂ)⁻¹) •
    unitarySchurEigenvectorVec data

private lemma normalizedUnitarySchurEigenvector_eigen
    {ι : Type u} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (data : SchurEigenvectorData ℂ ι A) :
    A *ᵥ ⇑(normalizedUnitarySchurEigenvector data) =
      data.eigenvalue • ⇑(normalizedUnitarySchurEigenvector data) := by
  classical
  let c : ℂ := ((‖unitarySchurEigenvectorVec data‖ : ℂ)⁻¹)
  have hcoe :
      ⇑(normalizedUnitarySchurEigenvector data) = c • data.vector := by
    ext i
    simp [normalizedUnitarySchurEigenvector, unitarySchurEigenvectorVec, c]
  calc
    A *ᵥ ⇑(normalizedUnitarySchurEigenvector data) =
        A *ᵥ (c • data.vector) := by
          rw [hcoe]
    _ = c • (A *ᵥ data.vector) := by
          rw [Matrix.mulVec_smul]
    _ = c • (data.eigenvalue • data.vector) := by
          rw [data.eigen_eq]
    _ = data.eigenvalue • (c • data.vector) := by
          ext i
          simp [mul_comm, mul_assoc]
    _ = data.eigenvalue • ⇑(normalizedUnitarySchurEigenvector data) := by
          rw [hcoe]

/-- Unitary matrix of an orthonormal basis whose head vector is the
normalized eigenvector chosen for the complex matrix `A`. -/
noncomputable def unitarySchurStepQ
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  let data := schurEigenvectorData A
  let basis := EuclideanSpace.orthonormalBasisWithVector (headElem (α := ι))
    (normalizedUnitarySchurEigenvector data)
    (norm_smul_inv_norm (𝕜 := ℂ) (fun h => data.vector_ne_zero ((WithLp.toLp_eq_zero 2).mp h)))
  matrixOfOrthonormalBasis basis.1

/-- The matrix formed from the orthonormal completion of the normalized
eigenvector of `A` is unitary. -/
lemma unitarySchurStepQ_unitary
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    IsUnitaryMatrix (unitarySchurStepQ A) := by
  unfold unitarySchurStepQ
  exact matrixOfOrthonormalBasis_unitary _

/-- The head column of `unitarySchurStepQ A` is an eigenvector of `A`
for the eigenvalue chosen by `schurEigenvectorData A`. -/
lemma unitarySchurStepQ_head_col_eigen
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    A *ᵥ
        ((unitarySchurStepQ A) *ᵥ
          (Pi.single (headElem (α := ι)) (1 : ℂ))) =
      (schurEigenvectorData (K := ℂ) (ι := ι) A).eigenvalue •
        ((unitarySchurStepQ A) *ᵥ
          (Pi.single (headElem (α := ι)) (1 : ℂ))) := by
  classical
  let data := schurEigenvectorData (K := ℂ) (ι := ι) A
  let basis := EuclideanSpace.orthonormalBasisWithVector (headElem (α := ι))
    (normalizedUnitarySchurEigenvector data)
    (norm_smul_inv_norm (𝕜 := ℂ) (fun h => data.vector_ne_zero ((WithLp.toLp_eq_zero 2).mp h)))
  let b := basis.1
  have hhead :
      (matrixOfOrthonormalBasis b) *ᵥ
          (Pi.single (headElem (α := ι)) (1 : ℂ)) =
        ⇑(normalizedUnitarySchurEigenvector data) := by
    rw [matrixOfOrthonormalBasis_mulVec_single]
    exact congrArg (fun v : EuclideanSpace ℂ ι => ⇑v)
      basis.2
  change
    A *ᵥ
        ((matrixOfOrthonormalBasis b) *ᵥ
          (Pi.single (headElem (α := ι)) (1 : ℂ))) =
      data.eigenvalue •
        ((matrixOfOrthonormalBasis b) *ᵥ
          (Pi.single (headElem (α := ι)) (1 : ℂ)))
  rw [hhead]
  exact normalizedUnitarySchurEigenvector_eigen data

/-- Conjugating a complex matrix by `unitarySchurStepQ A` and its adjoint
makes the lower-left head-tail block vanish. -/
lemma unitarySchurStepQ_ready
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) :
    SchurDescentReady ℂ ι ((unitarySchurStepQ A)ᴴ * A * (unitarySchurStepQ A)) := by
  classical
  let Q := unitarySchurStepQ A
  have hQ : IsUnitaryMatrix Q := unitarySchurStepQ_unitary A
  have hready :
      SchurDescentReady ℂ ι (Q⁻¹ * A * Q) :=
    schurDescentReady_of_head_col_eigen
      (invertibleMatrix_of_isUnitaryMatrix hQ)
      (by
        simpa [Q] using unitarySchurStepQ_head_col_eigen A)
  have hQinv : Q⁻¹ = Qᴴ := by
    apply Matrix.inv_eq_right_inv
    exact hQ.2
  simpa [Q, hQinv] using hready

/-- Concrete one-step unitary Schur oracle over complex matrices. -/
noncomputable def unitarySchurStepOracle :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      UnitarySchurStepOracle ι :=
  fun {_ι} _ _ _ _ =>
    { Q := fun A => unitarySchurStepQ A
      unitary_Q := fun A => unitarySchurStepQ_unitary A
      ready := fun A => unitarySchurStepQ_ready A }

end MatDecompFormal.Instances
