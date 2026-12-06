/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Tridiagonalization.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Tridiagonalization.Concrete
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Existence
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Givens.Complex
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.OrthogonalHessenberg.Householder.Complex

/-!
# Hermitian unitary tridiagonalization

The concrete Gram–Schmidt boundary descent gives unitary tridiagonalization, and
normal spectral decomposition supplies a separate identity-transform lift oracle.
The Householder and Givens variants record boundary-step factorizations and
final-factor product traces.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix

variable {ι : Type*}

/-- A unitary diagonalization of a Hermitian matrix gives a unitary
tridiagonalization with the same unitary factor and diagonal matrix. -/
theorem hasUnitaryTridiagonalization_of_hasNormalSpectral
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ}
    (hHerm : A.IsHermitian) (hSpec : HasNormalSpectral A) :
    HasUnitaryTridiagonalization A := by
  rcases hSpec with ⟨U, D, hU, hD, hEq⟩
  have hD_eq : D = Uᴴ * A * U :=
    unitary_similarity_target_eq hU hEq
  have hDHerm : D.IsHermitian := by
    rw [hD_eq]
    exact isHermitian_unitarySimilarity hHerm
  exact ⟨U, D, hU, isTridiagonal_of_isDiag hD, hDHerm, hEq⟩

/-- A Hermitian complex matrix on a finite linear order has a unitary
tridiagonalization given by its normal spectral decomposition. -/
theorem exists_unitary_tridiagonalization_spectral
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A :=
  hasUnitaryTridiagonalization_of_hasNormalSpectral hA
    (exists_normal_spectral_decomposition A (isNormalMatrix_of_isHermitian hA))

/-- The spectral step oracle takes the identity as its unitary transform and
uses normal spectral decomposition to supply the Hermitian lift. -/
noncomputable def tridiagonalizationSpectralStepOracle
    (ι : Type u) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    TridiagonalizationStepOracle ι where
  Q := fun _ => 1
  unitary_Q := fun _ => isUnitaryMatrix_one
  liftReady := by
    intro _A _hTail hHerm
    exact exists_unitary_tridiagonalization_spectral _ hHerm

/-- A Hermitian complex matrix on a finite linear order has a unitary
tridiagonalization by descent with the Gram–Schmidt boundary step. -/
theorem exists_unitary_tridiagonalization
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A := by
  exact exists_unitary_tridiagonalization_boundary_framework_oracle
    tridiagonalizationBoundaryStepOracle A hA

/-- The Gram–Schmidt boundary step and the boundary descent driver give a
unitary tridiagonalization of a Hermitian complex matrix. -/
alias exists_unitary_tridiagonalization_boundary_framework :=
  exists_unitary_tridiagonalization

/--
Hermitian unitary tridiagonalization obtained through the complex Householder
unitary Hessenberg boundary route.
-/
theorem exists_unitary_tridiagonalization_householder_boundary
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A :=
  exists_unitary_tridiagonalization_of_unitaryHessenbergOracle
    householderUnitaryBoundaryStepOracle A hA

/--
Hermitian unitary tridiagonalization obtained through the complex Givens
unitary Hessenberg boundary route.
-/
theorem exists_unitary_tridiagonalization_givens_boundary
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasUnitaryTridiagonalization A :=
  exists_unitary_tridiagonalization_of_unitaryHessenbergOracle
    givensUnitaryBoundaryStepOracle A hA

/-- A unitary tridiagonalization whose final similarity factor is an ordered
product of concrete complex Householder matrices. -/
abbrev ComplexHouseholderTridiagonalizationTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) : Prop :=
  TridiagonalizationTrace IsComplexHouseholderMatrix A

/-- A unitary tridiagonalization whose final similarity factor is an ordered
product of normalized embedded two-coordinate complex Givens rotations. -/
abbrev ComplexGivensTridiagonalizationTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) : Prop :=
  TridiagonalizationTrace IsComplexGivensMatrix A

/-- A concrete Householder final-factor trace gives a unitary tridiagonalization
with the same similarity factor and tridiagonal matrix. -/
theorem hasUnitaryTridiagonalization_of_complexHouseholderTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} :
    ComplexHouseholderTridiagonalizationTrace A →
      HasUnitaryTridiagonalization A :=
  hasUnitaryTridiagonalization_of_product

/-- A concrete Givens final-factor trace gives a unitary tridiagonalization with
the same similarity factor and tridiagonal matrix. -/
theorem hasUnitaryTridiagonalization_of_complexGivensTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} :
    ComplexGivensTridiagonalizationTrace A →
      HasUnitaryTridiagonalization A :=
  hasUnitaryTridiagonalization_of_product

/-- A unitary tridiagonalization of `A` together with a factorization of the
fixed step matrix into complex Householder matrices at every positive complex
Hessenberg boundary input. The factorization is local to each boundary input. -/
structure ComplexHouseholderTridiagonalizationStepTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : Prop where
  decomposition : HasUnitaryTridiagonalization A
  boundaryStepProduct :
    ∀ x_sub : PosHessenbergBoundaryUniverse.{u} ℂ,
      IsProductOf
        (IsComplexHouseholderMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub))
        (householderBoundaryStepQ x_sub)

/-- A unitary tridiagonalization of `A` together with an ordered factorization
of the fixed step matrix into embedded two-coordinate complex Givens rotations
at every positive complex Hessenberg boundary input. -/
structure ComplexGivensTridiagonalizationStepTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) : Prop where
  decomposition : HasUnitaryTridiagonalization A
  boundaryStepProduct :
    ∀ x_sub : PosHessenbergBoundaryUniverse.{u} ℂ,
      IsProductOf
        (IsComplexGivensMatrix (hne := posHessenbergBoundaryUniverse_nonempty x_sub))
        (givensBoundaryStepQ x_sub)

/-- A Householder boundary-step certificate supplies its unitary tridiagonalization. -/
theorem hasUnitaryTridiagonalization_of_complexHouseholderStepTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ} :
    ComplexHouseholderTridiagonalizationStepTrace A →
      HasUnitaryTridiagonalization A :=
  ComplexHouseholderTridiagonalizationStepTrace.decomposition

/-- A Givens boundary-step certificate supplies its unitary tridiagonalization. -/
theorem hasUnitaryTridiagonalization_of_complexGivensStepTrace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι ℂ} :
    ComplexGivensTridiagonalizationStepTrace A →
      HasUnitaryTridiagonalization A :=
  ComplexGivensTridiagonalizationStepTrace.decomposition

/-- For Hermitian `A`, Householder boundary descent gives a unitary
tridiagonalization and a concrete Householder product for the step at every
positive complex Hessenberg boundary input. -/
def exists_householder_tridiagonalization_with_boundary_step_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ComplexHouseholderTridiagonalizationStepTrace A := by
  exact
    { decomposition := exists_unitary_tridiagonalization_householder_boundary A hA
      boundaryStepProduct := fun x_sub =>
        householderBoundaryStepQ_isProductOfComplexHouseholderMatrix x_sub }

/-- For Hermitian `A`, Givens boundary descent gives a unitary tridiagonalization
and a product of embedded complex Givens rotations for the step at every positive
complex Hessenberg boundary input. -/
def exists_givens_tridiagonalization_with_boundary_step_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    ComplexGivensTridiagonalizationStepTrace A := by
  exact
    { decomposition := exists_unitary_tridiagonalization_givens_boundary A hA
      boundaryStepProduct := fun x_sub =>
        givensBoundaryStepQ_isProductOfComplexGivensMatrix x_sub }

/-- A Hermitian matrix has a unitary tridiagonalization and a Householder
product certificate for every positive boundary step. -/
alias exists_householder_tridiagonalization_with_step_trace :=
  exists_householder_tridiagonalization_with_boundary_step_trace

/-- A Hermitian matrix has a unitary tridiagonalization and a Givens
product certificate for every positive boundary step. -/
alias exists_givens_tridiagonalization_with_step_trace :=
  exists_givens_tridiagonalization_with_boundary_step_trace

/-- For Hermitian `A`, the Householder boundary reduction gives a unitary
tridiagonalization whose final factor is an ordered product of unitary matrices
admitted by the Householder route label. -/
theorem exists_householder_product_tridiagonalization
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasHouseholderProductTridiagonalization A :=
  hasHouseholderProductTridiagonalization_of_hasUnitary
    (exists_householder_tridiagonalization_with_boundary_step_trace A hA).decomposition

/-- For Hermitian `A`, the Givens boundary reduction gives a unitary
tridiagonalization whose final factor is an ordered product of unitary matrices
admitted by the Givens route label. -/
theorem exists_givens_product_tridiagonalization
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HasGivensProductTridiagonalization A :=
  hasGivensProductTridiagonalization_of_hasUnitary
    (exists_givens_tridiagonalization_with_boundary_step_trace A hA).decomposition

/-- A Hermitian matrix has a unitary tridiagonalization whose final similarity
factor is a product of Householder-tagged unitary matrices. The witness
describes the final factor and may use a singleton list. -/
theorem exists_householder_tridiagonalization_with_product_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HouseholderTridiagonalizationTrace A :=
  exists_householder_product_tridiagonalization A hA

/-- A Hermitian matrix has a unitary tridiagonalization whose final similarity
factor is a product of Givens-tagged unitary matrices. The witness describes the
final factor and may use a singleton list. -/
theorem exists_givens_tridiagonalization_with_product_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    GivensTridiagonalizationTrace A :=
  exists_givens_product_tridiagonalization A hA

/-- A Hermitian matrix admits a tridiagonalization with a Householder-tagged
product trace of the final unitary factor. -/
theorem exists_householder_tridiagonalization_with_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    HouseholderTridiagonalizationTrace A :=
  exists_householder_product_tridiagonalization A hA

/-- A Hermitian matrix admits a tridiagonalization with a Givens-tagged
product trace of the final unitary factor. -/
theorem exists_givens_tridiagonalization_with_trace
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    GivensTridiagonalizationTrace A :=
  exists_givens_product_tridiagonalization A hA

end MatDecompFormal.Instances
