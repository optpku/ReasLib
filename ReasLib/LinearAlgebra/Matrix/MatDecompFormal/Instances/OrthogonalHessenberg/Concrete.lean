/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Strategy

/-!
# Concrete Unitary Hessenberg Step

Extending the normalized boundary column to an orthonormal basis gives a
unitary change of basis whose adjoint sends the column to one supported at the
least index. This boundary step supplies the oracle for unitary Hessenberg
reduction of complex matrices.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open InnerProductSpace
open MatDecompFormal.Framework

/-- Boundary column as a vector in complex Euclidean space. -/
noncomputable def boundaryColumnVec
    {ι : Type u} [Fintype ι] (c : Matrix ι Unit ℂ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => c i ())

/-- The Euclidean vector of a nonzero boundary column is nonzero. -/
lemma boundaryColumnVec_ne_zero
    {ι : Type u} [Fintype ι] {c : Matrix ι Unit ℂ} (hc : c ≠ 0) :
    boundaryColumnVec c ≠ 0 := by
  intro hvec
  apply hc
  have hfun : (fun i => c i ()) = 0 := (WithLp.toLp_eq_zero 2).mp hvec
  ext i j
  cases j
  exact congrFun hfun i

/-- Normalized nonzero boundary column. -/
noncomputable def normalizedBoundaryColumn
    {ι : Type u} [Fintype ι] (c : Matrix ι Unit ℂ) (_hc : c ≠ 0) :
    EuclideanSpace ℂ ι :=
  ((‖boundaryColumnVec c‖ : ℂ)⁻¹) • boundaryColumnVec c

/-- Scaling a nonzero boundary column by its inverse norm gives a unit vector. -/
lemma normalizedBoundaryColumn_norm
    {ι : Type u} [Fintype ι] (c : Matrix ι Unit ℂ) (hc : c ≠ 0) :
    ‖normalizedBoundaryColumn c hc‖ = 1 := by
  exact norm_smul_inv_norm (𝕜 := ℂ) (boundaryColumnVec_ne_zero hc)

/--
An orthonormal basis whose head vector is the normalized active boundary
column, with the standard basis used in the zero-column case.
-/
noncomputable def boundaryColumnBasis
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [hne : Nonempty ι]
    (c : Matrix ι Unit ℂ) :
    OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := by
  classical
  exact if hc : c = 0 then
    EuclideanSpace.basisFun ι ℂ
  else
    (EuclideanSpace.orthonormalBasisWithVector (headElem (α := ι))
      (normalizedBoundaryColumn c hc) (normalizedBoundaryColumn_norm c hc)).1

/-- For a nonzero boundary column, the basis vector at the least index is the normalized column. -/
lemma boundaryColumnBasis_head
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [hne : Nonempty ι]
    (c : Matrix ι Unit ℂ) (hc : c ≠ 0) :
    boundaryColumnBasis c (headElem (α := ι)) =
      normalizedBoundaryColumn c hc := by
  classical
  simpa only [boundaryColumnBasis, dite_eq_right hc] using
    (EuclideanSpace.orthonormalBasisWithVector (headElem (α := ι))
      (normalizedBoundaryColumn c hc) (normalizedBoundaryColumn_norm c hc)).2

/-- Concrete unitary factor that clears the active boundary column. -/
noncomputable def unitaryBoundaryStepQ
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    Matrix x_sub.1.ι x_sub.1.ι ℂ :=
  matrixOfOrthonormalBasis
    (boundaryColumnBasis (hne := posHessenbergBoundaryUniverse_nonempty x_sub) x_sub.1.c)

/-- The orthonormal-basis matrix for a positive-dimensional boundary object is unitary. -/
lemma unitaryBoundaryStepQ_unitary
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    IsUnitaryMatrix (unitaryBoundaryStepQ x_sub) :=
  matrixOfOrthonormalBasis_unitary
    (boundaryColumnBasis (hne := posHessenbergBoundaryUniverse_nonempty x_sub) x_sub.1.c)

/-- For a positive-dimensional complex Hessenberg boundary object, the adjoint
of the basis step matrix sends the protected column to one supported at the least index. -/
lemma unitaryBoundaryStepQ_ready
    (x_sub : PosHessenbergBoundaryUniverse.{u} ℂ) :
    HessenbergBoundaryReady
      (unitaryHessenbergBoundarySimilarityObject
        (x_sub : HessenbergBoundaryUniverse.{u} ℂ)
        (unitaryBoundaryStepQ x_sub)) := by
  classical
  intro hne i hi
  by_cases hc : x_sub.1.c = 0
  · change ((unitaryBoundaryStepQ x_sub)ᴴ * x_sub.1.c) i () = 0
    rw [hc, Matrix.mul_zero]
    rfl
  · let b : OrthonormalBasis x_sub.1.ι ℂ (EuclideanSpace ℂ x_sub.1.ι) :=
      boundaryColumnBasis (hne := posHessenbergBoundaryUniverse_nonempty x_sub) x_sub.1.c
    let head : x_sub.1.ι := @headElem x_sub.1.ι _ _ hne
    let Q : Matrix x_sub.1.ι x_sub.1.ι ℂ := matrixOfOrthonormalBasis b
    let v : EuclideanSpace ℂ x_sub.1.ι := boundaryColumnVec x_sub.1.c
    have hbhead : b head =
        normalizedBoundaryColumn x_sub.1.c hc := by
      exact boundaryColumnBasis_head
        (hne := posHessenbergBoundaryUniverse_nonempty x_sub) x_sub.1.c hc
    have hneNorm : ‖v‖ ≠ 0 := by
      simpa [v] using boundaryColumnVec_ne_zero hc
    have hvec : v = (‖v‖ : ℂ) • b head := by
      calc
        v = (‖v‖ : ℂ) • (((‖v‖ : ℂ)⁻¹) • v) := by
          rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hneNorm), one_smul]
      _ = (‖v‖ : ℂ) • b head := by
          rw [hbhead]
          simp [normalizedBoundaryColumn, v]
    have hvec_ofLp :
        v.ofLp = (‖v‖ : ℂ) • (b head).ofLp := by
      exact congrArg WithLp.ofLp hvec
    have hmul :
        Qᴴ *ᵥ v.ofLp =
          (‖v‖ : ℂ) • (Pi.single head (1 : ℂ) : x_sub.1.ι → ℂ) := by
      calc
        Qᴴ *ᵥ v.ofLp =
            Qᴴ *ᵥ ((‖v‖ : ℂ) • (b head).ofLp) := by
              rw [hvec_ofLp]
        _ = (‖v‖ : ℂ) •
            (Qᴴ *ᵥ (b head).ofLp) := by
              rw [mulVec_smul]
        _ = (‖v‖ : ℂ) •
            (Pi.single head (1 : ℂ) : x_sub.1.ι → ℂ) := by
              simpa [Q] using
                congrArg ((‖v‖ : ℂ) • ·)
                  (conjTranspose_matrixOfOrthonormalBasis_mulVec b head)
    have hentry := congrFun hmul i
    have hzero :
        (Qᴴ *ᵥ v.ofLp) i = 0 := by
      have hi' : i ≠ head := hi
      have hsingle : (Pi.single head (1 : ℂ) : x_sub.1.ι → ℂ) i = 0 :=
        Pi.single_eq_of_ne (M := fun _ => ℂ) hi' 1
      calc
        _ = (‖v‖ : ℂ) * ((Pi.single head (1 : ℂ) : x_sub.1.ι → ℂ) i) := hentry
        _ = 0 := by rw [hsingle, mul_zero]
    change (Qᴴ * x_sub.1.c) i () = 0
    exact hzero

/-- Concrete nonconstructive unitary boundary oracle. -/
noncomputable def unitaryHessenbergBoundaryStepOracle :
    UnitaryHessenbergBoundaryStepOracle.{u} where
  Q := unitaryBoundaryStepQ
  unitary_Q := unitaryBoundaryStepQ_unitary
  ready := unitaryBoundaryStepQ_ready

/-- Unconditional unitary Hessenberg reduction over `ℂ`. -/
theorem exists_unitary_hessenberg_reduction_complex
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    HasUnitaryHessenberg A :=
  exists_unitary_hessenberg_reduction unitaryHessenbergBoundaryStepOracle A

/-- The final unitary Hessenberg factorization of a complex matrix, with the
`"orthonormal-basis-boundary"` route tag. -/
theorem exists_unitary_hessenberg_reduction_complex_with_witness_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) :
    UnitaryHessenbergTrace "orthonormal-basis-boundary" A :=
  witnessData_of_hasUnitaryHessenberg
    "orthonormal-basis-boundary"
    (exists_unitary_hessenberg_reduction_complex A)

end MatDecompFormal.Instances
