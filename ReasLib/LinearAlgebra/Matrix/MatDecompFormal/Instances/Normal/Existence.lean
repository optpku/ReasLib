/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Direct

/-!
# Normal matrix spectral decomposition

Every normal complex square matrix admits a unitary diagonalization by square
descent using the joint eigenspaces of its commuting Hermitian parts. The same
descent takes explicit similarity and lift laws, diagonalization oracles, or
joint eigenbases as inputs.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- A normal matrix satisfies the spectral predicate in the square induction base case.
Either base hypothesis forces its index type to be empty. -/
theorem normalSpectral_base_univ (x : SquareUniverse ℂ) :
    ((∀ (x_sub : PosSquareUniverse ℂ), (x_sub : SquareUniverse ℂ) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      NormalSpectral_P x := by
  intro hx _hNormal
  have hzero : Fintype.card x.ι = 0 := squareSubtypeBaseDimEqZero x hx
  have hempty : IsEmpty x.ι := Fintype.card_eq_zero_iff.mp hzero
  have hsub : Subsingleton x.ι := ⟨fun i _ => (hempty.false i).elim⟩
  exact @base_normalSpectral_subsingleton x.ι (SquareUniverse.fintype_ι x)
    (SquareUniverse.decEq_ι x) hsub x.A

/--
The square descent strategy for normal spectral decomposition, with core
moves from the unitary-similarity oracle and transport and lift laws from the
supplied hooks.
-/
noncomputable def normal_strategy_data
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι)
    (hooks : NormalDescentHooks oracle) :
    SquareStrategyData ℂ NormalSpectral_P :=
  mkSquareStrategyData
    (normal_strategy_core oracle)
    (normal_strategy_proof oracle hooks)

/--
The square subtype induction driver for the normal spectral predicate, built
from the zero-dimensional base law and the strategy determined by the
unitary-similarity oracle and descent hooks.
-/
noncomputable def normal_framework_inst
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι)
    (hooks : NormalDescentHooks oracle) :
    SquareSubtypeInductionInstance ℂ :=
  mkSquareSubtypeInductionInstanceFromStrategy
    NormalSpectral_P
    normalSpectral_base_univ
    (normal_strategy_data oracle hooks)

/--
A normal complex matrix admits a unitary diagonalization by square descent given
a unitary-similarity oracle family and explicit laws for transporting and lifting
decompositions along that descent.
-/
theorem normalSpectral_ofDescentHooks
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalSimilarityOracle κ)
    (hooks : NormalDescentHooks oracle)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  have hP :
      (normal_framework_inst oracle hooks).P (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := normal_framework_inst oracle hooks) A
  exact hP hA

/--
A normal complex matrix admits a unitary diagonalization if a family of unitary
similarities sends each matrix to a nonnormal or head-tail block-ready conjugate.
Block lifting, tail normality, and unitary-similarity transport supply the descent laws.
-/
theorem normalSpectral_ofSimilarityOracle
    (oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalSimilarityOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  exact normalSpectral_ofDescentHooks
    oracle (normal_descent_hooks oracle) A hA

/--
A normal complex matrix admits a unitary diagonalization if each normal matrix
on a nonempty index type can be unitarily conjugated to one with vanishing
head-tail off-diagonal blocks. The resulting similarity family handles nonnormal
matrices through the nonnormal branch of descent readiness.
-/
theorem normalSpectral_ofBlockReadyOracle
    (blockOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalBlockReadyOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let oracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalSimilarityOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalSimilarityOracleOfBlockReady κ (blockOracle (κ := κ))
  exact normalSpectral_ofSimilarityOracle oracle A hA

/--
A normal complex matrix admits a unitary diagonalization by square descent
given a family supplying a unitary diagonalizer for each normal matrix on a
nonempty index type.
-/
theorem normalSpectral_ofDiagonalizationOracle
    (diagOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalDiagonalizationOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let blockOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalBlockReadyOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalBlockReadyOracleOfDiagonalization κ (diagOracle (κ := κ))
  exact normalSpectral_ofBlockReadyOracle blockOracle A hA

/--
A normal complex matrix admits a unitary diagonalization if each normal matrix
on a nonempty index type has parts that recombine as a real part plus
`Complex.I` times an imaginary part, with a common unitary diagonalizer.
-/
theorem normalSpectral_ofHermitianPairOracle
    (pairOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPairDiagonalizationOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let diagOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalDiagonalizationOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalDiagonalizationOracleOfHermitianPair κ (pairOracle (κ := κ))
  exact normalSpectral_ofDiagonalizationOracle diagOracle A hA

/--
A normal complex matrix admits a unitary diagonalization given simultaneous
unitary diagonalizers for the canonical Hermitian real and imaginary parts of
all normal matrices on nonempty index types.
-/
theorem normalSpectral_ofHermitianPartsOracle
    (partsOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartSimultaneousDiagonalizationOracle κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let pairOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPairDiagonalizationOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPairOracleOfParts κ (partsOracle (κ := κ))
  exact normalSpectral_ofHermitianPairOracle pairOracle A hA

/--
A normal complex matrix admits a unitary diagonalization given an orthonormal
simultaneous eigenbasis for the canonical Hermitian real and imaginary parts
of each normal matrix on a nonempty index type.
-/
theorem normalSpectral_ofJointEigenbasis
    (joint :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasis κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let partsOracle :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartSimultaneousDiagonalizationOracle κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartOracleOfJointEigenbasis κ (joint (κ := κ))
  exact normalSpectral_ofHermitianPartsOracle partsOracle A hA

/--
A normal complex matrix admits a unitary diagonalization given, for each normal
matrix on a nonempty index type, a coordinate-indexed orthonormal basis
subordinate to the joint eigenspaces of its canonical Hermitian parts.
-/
theorem normalSpectral_ofSubordinateBasis
    (sub :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinate κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let joint :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasis κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartJointEigenbasisOfSubordinate κ (sub (κ := κ))
  exact normalSpectral_ofJointEigenbasis joint A hA

/--
A normal complex matrix admits a unitary diagonalization given, for each normal
matrix on a nonempty index type `κ`, a `Fin (Fintype.card κ)`-indexed orthonormal
basis subordinate to the joint eigenspaces of its canonical Hermitian parts.
-/
theorem normalSpectral_ofFinSubordinateBasis
    (subFin :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateFin κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let sub :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinate κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartSubordinateOfFin κ (subFin (κ := κ))
  exact normalSpectral_ofSubordinateBasis sub A hA

/--
A normal complex matrix admits a unitary diagonalization given, for each normal
matrix on a nonempty index type, a finite labelled family of joint eigenspaces of
its Hermitian parts and a subordinate cardinality-indexed orthonormal basis.
-/
theorem normalSpectral_ofFiniteJointSubordinate
    (γ : Type v)
    [Fintype γ] [DecidableEq γ]
    (finite :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartFiniteJointSubordinate κ γ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let subFin :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateFin κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartSubordinateFinOfFiniteJoint κ γ (finite (κ := κ))
  exact normalSpectral_ofFinSubordinateBasis subFin A hA

/--
A normal complex matrix admits a unitary diagonalization given orthonormal bases
subordinate to the joint eigenspaces of the Hermitian parts of each normal matrix
on a nonempty index type, indexed by a fixed finite dependent sum over finite labels.
-/
theorem normalSpectral_ofSigmaBasis
    (γ : Type v)
    [Fintype γ] [DecidableEq γ]
    (subSigma :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateSigma κ γ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let subFin :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateFin κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartSubordinateFinOfSigma κ γ (subSigma (κ := κ))
  exact normalSpectral_ofFinSubordinateBasis subFin A hA

/--
A normal complex matrix admits a unitary diagonalization given orthonormal bases
subordinate to the joint eigenspaces of the Hermitian parts, indexed by a fixed
finite dependent sum over arbitrary outer labels. This permits labels indexed by
all pairs of complex eigenvalues.
-/
theorem normalSpectral_ofGeneralSigmaBasis
    (γ : Type v)
    (subSigma :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateGeneralSigma κ γ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let subFin :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateFin κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartSubordinateFinOfGeneralSigma κ γ (subSigma (κ := κ))
  exact normalSpectral_ofFinSubordinateBasis subFin A hA

/--
A normal complex matrix admits a unitary diagonalization given subordinate
orthonormal bases indexed by finite dependent sums with fixed outer labels and
fibers that can vary with the normal input. For a joint eigenspace of the
Hermitian parts, such a fiber can be indexed by its dimension, as in
`DirectSum.IsInternal.collectedOrthonormalBasis`.
-/
theorem normalSpectral_ofDependentSigmaBasis
    (γ : Type v)
    (subSigma :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateDependentSigma κ γ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let subFin :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateFin κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartSubordinateFinOfDependentSigma κ γ (subSigma (κ := κ))
  exact normalSpectral_ofFinSubordinateBasis subFin A hA

/--
A normal complex matrix admits a unitary diagonalization given subordinate
orthonormal bases indexed by finite dependent sums whose labels and fibers can
both vary with the normal input. The labels can be taken from the product of
the eigenvalue subtypes of the Hermitian real and imaginary parts.
-/
theorem normalSpectral_ofMatrixSigmaBasis
    (subSigma :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateMatrixSigma κ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let subFin :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateFin κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartSubordinateFinOfMatrixSigma κ (subSigma (κ := κ))
  exact normalSpectral_ofFinSubordinateBasis subFin A hA

/--
Every normal complex square matrix on a finite, decidably equal, linearly
ordered index type admits a unitary diagonalization, including in dimension
zero. The joint eigenspaces of the commuting Hermitian real and imaginary
parts supply an orthonormal basis for the square descent construction.
-/
theorem exists_normal_spectral_decomposition
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    HasNormalSpectral A := by
  let subSigma :
      ∀ {κ : Type u} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ],
        NormalHermitianPartJointEigenbasisSubordinateMatrixSigma κ :=
    fun {κ} [Fintype κ] [DecidableEq κ] [LinearOrder κ] [Nonempty κ] =>
      normalHermitianPartMatrixSigma κ
  exact normalSpectral_ofMatrixSigmaBasis
    subSigma A hA

end MatDecompFormal.Instances
