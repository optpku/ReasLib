/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.Analysis.Matrix.OrthonormalBasis
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Components.Reductions.Submatrix
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.HeadTail
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Normal.Details

/-!
# Normal Matrix Strategy Core

Unitary similarity prepares a matrix for descent by the lower-right block of a head-tail split.
The descent predicate accepts nonnormal matrices and matrices whose off-diagonal blocks vanish.
For normal inputs, orthonormal bases of the joint eigenspaces of the Hermitian real and imaginary
parts assemble into a simultaneous eigenbasis that supplies the needed unitary diagonalization.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Abstractions
open MatDecompFormal.Components.Reductions
open MatDecompFormal.Framework

/-- Tail index obtained by removing the distinguished head element. -/
abbrev NormalTailIdx (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :=
  { a : ι // a ≠ headElem (α := ι) }

/--
The block-ready state for the normal-matrix descent step: after reindexing by
the head-tail equivalence, both off-diagonal blocks vanish.
-/
def NormalBlockReady
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) : Prop :=
  let A' := Matrix.reindex (headTailEquiv (α := ι)) (headTailEquiv (α := ι)) A
  A'.toBlocks₁₂ = 0 ∧ A'.toBlocks₂₁ = 0

/-- A diagonal matrix has zero off-diagonal blocks in the head-tail split. -/
lemma normalBlockReady_of_isDiag
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hDiag : A.IsDiag) :
    NormalBlockReady ι A := by
  let e := headTailEquiv (α := ι)
  have hDiag' : (Matrix.reindex e e A).IsDiag :=
    isDiag_reindex e hDiag
  dsimp [NormalBlockReady]
  constructor
  · ext i j
    exact hDiag' (by simp)
  · ext i j
    exact hDiag' (by simp)

/-- A matrix is ready for head-tail descent if it is nonnormal or if both off-diagonal
blocks vanish. In a proof of `IsNormalMatrix A → HasNormalSpectral A`, the nonnormal
case is discharged by contradiction when the lift receives normality. -/
def NormalDescentReady
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι]
    (A : Matrix ι ι ℂ) : Prop :=
  ¬ IsNormalMatrix A ∨ NormalBlockReady ι A

/-- Classical decision procedure for the normal descent predicate. -/
@[implicit_reducible]
noncomputable def normalBlockReadyDecidable
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    DecidablePred (fun A : Matrix ι ι ℂ => NormalDescentReady ι A) := by
  classical
  intro A
  exact inferInstance

/-- A unitary similarity for each matrix, with conjugate either nonnormal or head-tail block ready. -/
structure NormalSimilarityOracle
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  Q : Matrix ι ι ℂ → Matrix ι ι ℂ
  unitary_Q : ∀ A, IsUnitaryMatrix (Q A)
  descentReady : ∀ A, NormalDescentReady ι ((Q A)ᴴ * A * (Q A))

/-- A unitary similarity for each normal matrix whose conjugate has zero off-diagonal head-tail blocks. -/
structure NormalBlockReadyOracle
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  Q : (A : Matrix ι ι ℂ) → IsNormalMatrix A → Matrix ι ι ℂ
  unitary_Q : ∀ A hA, IsUnitaryMatrix (Q A hA)
  blockReady : ∀ A hA, NormalBlockReady ι ((Q A hA)ᴴ * A * (Q A hA))

/-- A unitary diagonalizer for each normal matrix. -/
structure NormalDiagonalizationOracle
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  Q : (A : Matrix ι ι ℂ) → IsNormalMatrix A → Matrix ι ι ℂ
  unitary_Q : ∀ A hA, IsUnitaryMatrix (Q A hA)
  diagonalizes : ∀ A hA, ((Q A hA)ᴴ * A * (Q A hA)).IsDiag

/-- Two matrix-valued parts `Hpart` and `Ipart`, with `A = Hpart A + Complex.I • Ipart A`
and a unitary matrix simultaneously diagonalizing both parts whenever `A` is normal. -/
structure NormalHermitianPairDiagonalizationOracle
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  Hpart : Matrix ι ι ℂ → Matrix ι ι ℂ
  Ipart : Matrix ι ι ℂ → Matrix ι ι ℂ
  Q : (A : Matrix ι ι ℂ) → IsNormalMatrix A → Matrix ι ι ℂ
  unitary_Q : ∀ A hA, IsUnitaryMatrix (Q A hA)
  recombine : ∀ A (_hA : IsNormalMatrix A), A = Hpart A + Complex.I • Ipart A
  diag_H : ∀ A (hA : IsNormalMatrix A), ((Q A hA)ᴴ * Hpart A * (Q A hA)).IsDiag
  diag_I : ∀ A (hA : IsNormalMatrix A), ((Q A hA)ᴴ * Ipart A * (Q A hA)).IsDiag

/-- A unitary matrix simultaneously diagonalizing the Hermitian real and imaginary parts
of each normal matrix. -/
structure NormalHermitianPartSimultaneousDiagonalizationOracle
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  Q : (A : Matrix ι ι ℂ) → IsNormalMatrix A → Matrix ι ι ℂ
  unitary_Q : ∀ A hA, IsUnitaryMatrix (Q A hA)
  diag_H : ∀ A (hA : IsNormalMatrix A),
    ((Q A hA)ᴴ * normalHermitianPart A * (Q A hA)).IsDiag
  diag_I : ∀ A (hA : IsNormalMatrix A),
    ((Q A hA)ᴴ * normalImagHermitianPart A * (Q A hA)).IsDiag

/-- A common orthonormal basis for the Hermitian real and imaginary parts of each normal matrix,
with the two eigenvalues and matrix-vector eigenvalue equations for each basis vector. -/
structure NormalHermitianPartJointEigenbasis
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  basis : (A : Matrix ι ι ℂ) → IsNormalMatrix A → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)
  H_eigenvalue : (A : Matrix ι ι ℂ) → IsNormalMatrix A → ι → ℂ
  I_eigenvalue : (A : Matrix ι ι ℂ) → IsNormalMatrix A → ι → ℂ
  H_eigen :
    ∀ A (hA : IsNormalMatrix A) j,
      normalHermitianPart A *ᵥ ⇑(basis A hA j) =
        H_eigenvalue A hA j • ⇑(basis A hA j)
  I_eigen :
    ∀ A (hA : IsNormalMatrix A) j,
      normalImagHermitianPart A *ᵥ ⇑(basis A hA j) =
        I_eigenvalue A hA j • ⇑(basis A hA j)

/-- A coordinate-indexed orthonormal basis for each normal matrix whose vectors lie in
the joint eigenspaces specified by their eigenvalue pairs. -/
structure NormalHermitianPartJointEigenbasisSubordinate
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  basis : (A : Matrix ι ι ℂ) → IsNormalMatrix A → OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)
  eigenPair : (A : Matrix ι ι ℂ) → IsNormalMatrix A → ι → ℂ × ℂ
  mem_joint :
    ∀ A (hA : IsNormalMatrix A) j,
      basis A hA j ∈
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA j).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA j).1)

/-- The initial segment of natural numbers with cardinality equal to that of `ι`. -/
abbrev NormalCardFin (ι : Type*) [Fintype ι] := Fin (Fintype.card ι)

/-- A joint-eigenspace orthonormal basis for each normal matrix indexed by `NormalCardFin ι`. -/
structure NormalHermitianPartJointEigenbasisSubordinateFin
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  basis :
    (A : Matrix ι ι ℂ) → IsNormalMatrix A →
      OrthonormalBasis (NormalCardFin ι) ℂ (EuclideanSpace ℂ ι)
  eigenPair : (A : Matrix ι ι ℂ) → IsNormalMatrix A → NormalCardFin ι → ℂ × ℂ
  mem_joint :
    ∀ A (hA : IsNormalMatrix A) j,
      basis A hA j ∈
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA j).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA j).1)

/-- Reindex a cardinality-indexed joint eigenbasis and its eigenvalue pairs by the matrix coordinates. -/
noncomputable def normalHermitianPartSubordinateOfFin
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (subFin : NormalHermitianPartJointEigenbasisSubordinateFin ι) :
    NormalHermitianPartJointEigenbasisSubordinate ι where
  basis := fun A hA =>
    (subFin.basis A hA).reindex (Fintype.equivOfCardEq (Fintype.card_fin _))
  eigenPair := fun A hA i =>
    subFin.eigenPair A hA ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
  mem_joint := by
    intro A hA i
    rw [OrthonormalBasis.reindex_apply]
    exact subFin.mem_joint A hA ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)

/-- A finite family of labelled joint eigenspaces for each normal matrix, with a
cardinality-indexed orthonormal basis subordinate to the labelled spaces. -/
structure NormalHermitianPartFiniteJointSubordinate
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Fintype γ] [DecidableEq γ] where
  eigenPair : (A : Matrix ι ι ℂ) → IsNormalMatrix A → γ → ℂ × ℂ
  space : (A : Matrix ι ι ℂ) → IsNormalMatrix A → γ → Submodule ℂ (EuclideanSpace ℂ ι)
  space_eq :
    ∀ A hA g,
      space A hA g =
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA g).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA g).1)
  basis :
    (A : Matrix ι ι ℂ) → IsNormalMatrix A →
      OrthonormalBasis (NormalCardFin ι) ℂ (EuclideanSpace ℂ ι)
  basisIndex : (A : Matrix ι ι ℂ) → IsNormalMatrix A → NormalCardFin ι → γ
  basis_mem : ∀ A (hA : IsNormalMatrix A) i, basis A hA i ∈ space A hA (basisIndex A hA i)

/-- Read the eigenvalue pair of each basis vector from its finite joint-eigenspace label. -/
noncomputable def normalHermitianPartSubordinateFinOfFiniteJoint
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Fintype γ] [DecidableEq γ]
    (finite : NormalHermitianPartFiniteJointSubordinate ι γ) :
    NormalHermitianPartJointEigenbasisSubordinateFin ι where
  basis := finite.basis
  eigenPair := fun A hA i => finite.eigenPair A hA (finite.basisIndex A hA i)
  mem_joint := by
    intro A hA i
    have hmem := finite.basis_mem A hA i
    rw [finite.space_eq A hA (finite.basisIndex A hA i)] at hmem
    exact hmem

-- Each sigma-indexed basis is defined over the exact Fintype witness stored in its
-- presentation. The converters pass this witness to reindex and its evaluation law.
/-- A joint eigenbasis for each normal matrix indexed by a fixed finite dependent sum,
with eigenvalue pairs indexed by the base labels and an equivalence to `NormalCardFin ι`. -/
structure NormalHermitianPartJointEigenbasisSubordinateSigma
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Fintype γ] [DecidableEq γ] where
  idx : γ → Type*
  fintype_sigma : Fintype (Σ g : γ, idx g)
  basis :
    (A : Matrix ι ι ℂ) → IsNormalMatrix A →
      @OrthonormalBasis (Σ g : γ, idx g) ℂ _ (EuclideanSpace ℂ ι) _ _ fintype_sigma
  eigenPair : (A : Matrix ι ι ℂ) → IsNormalMatrix A → γ → ℂ × ℂ
  reindexEquiv :
    (A : Matrix ι ι ℂ) → IsNormalMatrix A → (Σ g : γ, idx g) ≃ NormalCardFin ι
  mem_joint :
    ∀ A (hA : IsNormalMatrix A) (a : Σ g : γ, idx g),
      basis A hA a ∈
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA a.1).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA a.1).1)

/-- A joint eigenbasis with a fixed sigma index equipped with finiteness and decidable equality,
eigenvalue pairs for its base labels, and a cardinality reindexing equivalence. -/
structure NormalHermitianPartJointEigenbasisSubordinateGeneralSigma
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  idx : γ → Type*
  fintype_sigma : Fintype (Σ g : γ, idx g)
  decEq_sigma : DecidableEq (Σ g : γ, idx g)
  basis :
    (A : Matrix ι ι ℂ) → IsNormalMatrix A →
      @OrthonormalBasis (Σ g : γ, idx g) ℂ _ (EuclideanSpace ℂ ι) _ _ fintype_sigma
  eigenPair : (A : Matrix ι ι ℂ) → IsNormalMatrix A → γ → ℂ × ℂ
  reindexEquiv :
    (A : Matrix ι ι ℂ) → IsNormalMatrix A → (Σ g : γ, idx g) ≃ NormalCardFin ι
  mem_joint :
    ∀ A (hA : IsNormalMatrix A) (a : Σ g : γ, idx g),
      basis A hA a ∈
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA a.1).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA a.1).1)

/-- A joint eigenbasis indexed by a finite dependent sum with fixed base labels and fibers
varying with the normal matrix, together with eigenvalue pairs and a cardinality equivalence. -/
structure NormalHermitianPartJointEigenbasisSubordinateDependentSigma
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  idx : (A : Matrix ι ι ℂ) → IsNormalMatrix A → γ → Type*
  fintype_sigma : ∀ A hA, Fintype (Σ g : γ, idx A hA g)
  basis :
    (A : Matrix ι ι ℂ) → (hA : IsNormalMatrix A) →
      @OrthonormalBasis (Σ g : γ, idx A hA g) ℂ _ (EuclideanSpace ℂ ι) _ _
        (fintype_sigma A hA)
  eigenPair : (A : Matrix ι ι ℂ) → IsNormalMatrix A → γ → ℂ × ℂ
  reindexEquiv :
    (A : Matrix ι ι ℂ) → (hA : IsNormalMatrix A) →
      (Σ g : γ, idx A hA g) ≃ NormalCardFin ι
  mem_joint :
    ∀ A (hA : IsNormalMatrix A) (a : Σ g : γ, idx A hA g),
      basis A hA a ∈
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA a.1).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA a.1).1)

/-- A joint eigenbasis indexed by a finite dependent sum whose labels and fibers both vary
with the normal matrix, together with eigenvalue pairs and a cardinality equivalence. -/
structure NormalHermitianPartJointEigenbasisSubordinateMatrixSigma
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] where
  label : (A : Matrix ι ι ℂ) → IsNormalMatrix A → Type*
  label_fintype : ∀ A hA, Fintype (label A hA)
  idx : (A : Matrix ι ι ℂ) → (hA : IsNormalMatrix A) → label A hA → Type*
  fintype_sigma : ∀ A hA, Fintype (Σ g : label A hA, idx A hA g)
  basis :
    (A : Matrix ι ι ℂ) → (hA : IsNormalMatrix A) →
      @OrthonormalBasis (Σ g : label A hA, idx A hA g) ℂ _ (EuclideanSpace ℂ ι) _ _
        (fintype_sigma A hA)
  eigenPair :
    (A : Matrix ι ι ℂ) → (hA : IsNormalMatrix A) → label A hA → ℂ × ℂ
  reindexEquiv :
    (A : Matrix ι ι ℂ) → (hA : IsNormalMatrix A) →
      (Σ g : label A hA, idx A hA g) ≃ NormalCardFin ι
  mem_joint :
    ∀ A (hA : IsNormalMatrix A) (a : Σ g : label A hA, idx A hA g),
      basis A hA a ∈
        (Module.End.eigenspace (Matrix.toEuclideanLin (normalHermitianPart A))
            (eigenPair A hA a.1).2 ⊓
          Module.End.eigenspace (Matrix.toEuclideanLin (normalImagHermitianPart A))
            (eigenPair A hA a.1).1)

/-- Transport the fixed sigma-indexed joint eigenbasis and its eigenvalue pairs to `NormalCardFin ι`. -/
noncomputable def normalHermitianPartSubordinateFinOfSigma
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    [Fintype γ] [DecidableEq γ]
    (subSigma : NormalHermitianPartJointEigenbasisSubordinateSigma ι γ) :
    NormalHermitianPartJointEigenbasisSubordinateFin ι := by
  refine
    { basis := fun A hA =>
        @OrthonormalBasis.reindex _ _ ℂ _ _ _ _ subSigma.fintype_sigma _
          (subSigma.basis A hA) (subSigma.reindexEquiv A hA)
      eigenPair := fun A hA i =>
        subSigma.eigenPair A hA ((subSigma.reindexEquiv A hA).symm i).1
      mem_joint := ?_ }
  intro A hA i
  rw [@OrthonormalBasis.reindex_apply _ _ ℂ _ _ _ _ subSigma.fintype_sigma _
    (subSigma.basis A hA) (subSigma.reindexEquiv A hA) i]
  exact subSigma.mem_joint A hA ((subSigma.reindexEquiv A hA).symm i)

/-- Transport the joint eigenbasis with a fixed decidable sigma index and its eigenvalue pairs
to `NormalCardFin ι`. -/
noncomputable def normalHermitianPartSubordinateFinOfGeneralSigma
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (subSigma : NormalHermitianPartJointEigenbasisSubordinateGeneralSigma ι γ) :
    NormalHermitianPartJointEigenbasisSubordinateFin ι := by
  refine
    { basis := fun A hA =>
        @OrthonormalBasis.reindex _ _ ℂ _ _ _ _ subSigma.fintype_sigma _
          (subSigma.basis A hA) (subSigma.reindexEquiv A hA)
      eigenPair := fun A hA i =>
        subSigma.eigenPair A hA ((subSigma.reindexEquiv A hA).symm i).1
      mem_joint := ?_ }
  intro A hA i
  rw [@OrthonormalBasis.reindex_apply _ _ ℂ _ _ _ _ subSigma.fintype_sigma _
    (subSigma.basis A hA) (subSigma.reindexEquiv A hA) i]
  exact subSigma.mem_joint A hA ((subSigma.reindexEquiv A hA).symm i)

/-- Transport the joint eigenbasis with fixed labels and matrix-dependent fibers,
together with its eigenvalue pairs, to `NormalCardFin ι`. -/
noncomputable def normalHermitianPartSubordinateFinOfDependentSigma
    (ι γ : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (subSigma : NormalHermitianPartJointEigenbasisSubordinateDependentSigma ι γ) :
    NormalHermitianPartJointEigenbasisSubordinateFin ι := by
  refine
    { basis := fun A hA =>
        @OrthonormalBasis.reindex _ _ ℂ _ _ _ _ (subSigma.fintype_sigma A hA) _
          (subSigma.basis A hA) (subSigma.reindexEquiv A hA)
      eigenPair := fun A hA i =>
        subSigma.eigenPair A hA ((subSigma.reindexEquiv A hA).symm i).1
      mem_joint := ?_ }
  intro A hA i
  rw [@OrthonormalBasis.reindex_apply _ _ ℂ _ _ _ _ (subSigma.fintype_sigma A hA) _
    (subSigma.basis A hA) (subSigma.reindexEquiv A hA) i]
  exact subSigma.mem_joint A hA ((subSigma.reindexEquiv A hA).symm i)

/-- Transport the joint eigenbasis with matrix-dependent labels and fibers, together with
its eigenvalue pairs, to `NormalCardFin ι`. -/
noncomputable def normalHermitianPartSubordinateFinOfMatrixSigma
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (subSigma : NormalHermitianPartJointEigenbasisSubordinateMatrixSigma ι) :
    NormalHermitianPartJointEigenbasisSubordinateFin ι := by
  refine
    { basis := fun A hA =>
        @OrthonormalBasis.reindex _ _ ℂ _ _ _ _ (subSigma.fintype_sigma A hA) _
          (subSigma.basis A hA) (subSigma.reindexEquiv A hA)
      eigenPair := fun A hA i =>
        subSigma.eigenPair A hA ((subSigma.reindexEquiv A hA).symm i).1
      mem_joint := ?_ }
  intro A hA i
  rw [@OrthonormalBasis.reindex_apply _ _ ℂ _ _ _ _ (subSigma.fintype_sigma A hA) _
    (subSigma.basis A hA) (subSigma.reindexEquiv A hA) i]
  exact subSigma.mem_joint A hA ((subSigma.reindexEquiv A hA).symm i)

/-- The Euclidean linear map of the Hermitian real part of `A`. -/
noncomputable abbrev normalHOp
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Module.End ℂ (EuclideanSpace ℂ ι) :=
  Matrix.toEuclideanLin (normalHermitianPart A)

/-- The Euclidean linear map of the Hermitian imaginary part of `A`. -/
noncomputable abbrev normalIOp
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    Module.End ℂ (EuclideanSpace ℂ ι) :=
  Matrix.toEuclideanLin (normalImagHermitianPart A)

/-- Pairs of eigenvalues of the Hermitian real and imaginary parts, in that order. -/
noncomputable abbrev normalHermitianPartEigenLabel
    {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :=
  Prod (normalHOp A).Eigenvalues (normalIOp A).Eigenvalues

/-- The scalar pair associated to a joint label, with the imaginary-part eigenvalue first. -/
noncomputable abbrev normalHermitianPartEigenPair
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : normalHermitianPartEigenLabel A) : ℂ × ℂ :=
  ((p.2 : ℂ), (p.1 : ℂ))

/-- The intersection of the eigenspaces of the Hermitian real and imaginary parts at label `p`. -/
noncomputable abbrev normalHermitianPartEigenJointSpace
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (p : normalHermitianPartEigenLabel A) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  Module.End.eigenspace (normalHOp A) (p.1 : ℂ) ⊓
    Module.End.eigenspace (normalIOp A) (p.2 : ℂ)

/-- The scalar pair determines the joint eigenvalue label. -/
lemma normalHermitianPartEigenPair_injective
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    Function.Injective (fun p : normalHermitianPartEigenLabel A =>
      normalHermitianPartEigenPair A p) := by
  intro p q h
  rcases p with ⟨pH, pI⟩
  rcases q with ⟨qH, qI⟩
  have hI : pI = qI := Subtype.ext (Prod.ext_iff.mp h).1
  have hH : pH = qH := Subtype.ext (Prod.ext_iff.mp h).2
  simp [hH, hI]

/-- The joint eigenspaces of the two Hermitian parts are pairwise orthogonal. -/
lemma normalHermitianPartEigenJointSpace_orthogonalFamily
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    OrthogonalFamily ℂ
      (fun p : normalHermitianPartEigenLabel A =>
        ↥(normalHermitianPartEigenJointSpace A p))
      (fun p => (normalHermitianPartEigenJointSpace A p).subtypeₗᵢ) := by
  simpa [normalHermitianPartEigenJointSpace, normalHermitianPartEigenPair,
    normalHOp, normalIOp] using
    (LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace
      (normalHermitianPart_isSymmetric A) (normalImagHermitianPart_isSymmetric A)).comp
      (normalHermitianPartEigenPair_injective A)

private lemma iSup_inf_right_normalIOp_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (V : Submodule ℂ (EuclideanSpace ℂ ι)) :
    (⨆ γ : (normalIOp A).Eigenvalues,
        V ⊓ Module.End.eigenspace (normalIOp A) (γ : ℂ)) =
      (⨆ γ : ℂ, V ⊓ Module.End.eigenspace (normalIOp A) γ) := by
  apply le_antisymm
  · refine iSup_le ?_
    intro γ
    exact le_iSup_of_le (γ : ℂ) le_rfl
  · refine iSup_le ?_
    intro γ
    by_cases hγ : Module.End.eigenspace (normalIOp A) γ = ⊥
    · simp [hγ]
    · exact le_iSup_of_le (⟨γ, hγ⟩ : (normalIOp A).Eigenvalues) le_rfl

/-- The supremum over eigenvalue labels equals the supremum of joint eigenspaces over all scalar pairs. -/
lemma normalHermitianPartEigenJointSpace_iSup
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    (⨆ p : normalHermitianPartEigenLabel A,
        normalHermitianPartEigenJointSpace A p) =
      (⨆ α : ℂ, ⨆ γ : ℂ,
        Module.End.eigenspace (normalHOp A) α ⊓
          Module.End.eigenspace (normalIOp A) γ) := by
  rw [iSup_prod]
  calc
    (⨆ α : (normalHOp A).Eigenvalues,
        ⨆ γ : (normalIOp A).Eigenvalues,
          Module.End.eigenspace (normalHOp A) (α : ℂ) ⊓
            Module.End.eigenspace (normalIOp A) (γ : ℂ))
        =
      (⨆ α : (normalHOp A).Eigenvalues,
        ⨆ γ : ℂ,
          Module.End.eigenspace (normalHOp A) (α : ℂ) ⊓
            Module.End.eigenspace (normalIOp A) γ) := by
      simp_rw [iSup_inf_right_normalIOp_eigenvalues A]
    _ =
      (⨆ α : ℂ, ⨆ γ : ℂ,
        Module.End.eigenspace (normalHOp A) α ⊓
          Module.End.eigenspace (normalIOp A) γ) := by
      apply le_antisymm
      · refine iSup_le ?_
        intro α
        exact le_iSup_of_le (α : ℂ) le_rfl
      · refine iSup_le ?_
        intro α
        by_cases hα : Module.End.eigenspace (normalHOp A) α = ⊥
        · simp [hα]
        · exact le_iSup_of_le (⟨α, hα⟩ : (normalHOp A).Eigenvalues) le_rfl

/-- The joint eigenspaces of the two Hermitian parts span the Euclidean space for normal `A`. -/
lemma normalHermitianPartEigenJointSpace_iSup_top
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    (⨆ p : normalHermitianPartEigenLabel A,
        normalHermitianPartEigenJointSpace A p) = ⊤ := by
  rw [normalHermitianPartEigenJointSpace_iSup A]
  exact LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    (normalHermitianPart_isSymmetric A) (normalImagHermitianPart_isSymmetric A)
    (normalHermitian_imag_toEuclideanLin_commute A hA)

/-- For normal `A`, the joint eigenspaces indexed by eigenvalue labels form an internal direct sum. -/
lemma normalHermitianPartEigenJointSpace_internal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    DirectSum.IsInternal (fun p : normalHermitianPartEigenLabel A =>
      normalHermitianPartEigenJointSpace A p) := by
  classical
  refine (OrthogonalFamily.isInternal_iff ?orth).mpr ?_
  · exact normalHermitianPartEigenJointSpace_orthogonalFamily A
  · rw [Submodule.orthogonal_eq_bot_iff]
    exact normalHermitianPartEigenJointSpace_iSup_top A hA

/-- Assemble the standard orthonormal bases of the joint eigenspaces of a normal matrix
into an orthonormal basis of the ambient Euclidean space. -/
noncomputable def normalHermitianPartEigenCollectedBasis
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    OrthonormalBasis
      (Σ p : normalHermitianPartEigenLabel A,
        Fin (Module.finrank ℂ (normalHermitianPartEigenJointSpace A p))) ℂ
      (EuclideanSpace ℂ ι) := by
  classical
  refine
    (normalHermitianPartEigenJointSpace_internal A hA).collectedOrthonormalBasis
      ?orth ?basis
  · exact normalHermitianPartEigenJointSpace_orthogonalFamily A
  · exact fun p => stdOrthonormalBasis ℂ (normalHermitianPartEigenJointSpace A p)

/-- The index of the collected orthonormal basis is equivalent to `NormalCardFin ι`. -/
noncomputable def normalHermitianPartEigenCollectedEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A) :
    (Σ p : normalHermitianPartEigenLabel A,
      Fin (Module.finrank ℂ (normalHermitianPartEigenJointSpace A p))) ≃
      NormalCardFin ι := by
  classical
  let b := normalHermitianPartEigenCollectedBasis A hA
  exact Fintype.equivFinOfCardEq <| by
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact finrank_euclideanSpace

/-- Each collected basis vector lies in the joint eigenspace specified by its label. -/
lemma normalHermitianPartEigenCollectedBasis_mem
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsNormalMatrix A)
    (a : Σ p : normalHermitianPartEigenLabel A,
      Fin (Module.finrank ℂ (normalHermitianPartEigenJointSpace A p))) :
    normalHermitianPartEigenCollectedBasis A hA a ∈
      (Module.End.eigenspace (normalHOp A)
          (normalHermitianPartEigenPair A a.1).2 ⊓
        Module.End.eigenspace (normalIOp A)
          (normalHermitianPartEigenPair A a.1).1) := by
  exact
    (normalHermitianPartEigenJointSpace_internal A hA).collectedOrthonormalBasis_mem
      (normalHermitianPartEigenJointSpace_orthogonalFamily A)
      (fun p => stdOrthonormalBasis ℂ (normalHermitianPartEigenJointSpace A p)) a

set_option maxHeartbeats 800000 in
-- The structure fields contain dependent sigma indices, so elaboration needs a
-- larger heartbeat budget for the final field unification.
/-- The joint eigenspaces of the Hermitian parts give a sigma-indexed orthonormal basis
whose fibers are indexed by the dimensions of the corresponding joint eigenspaces. -/
noncomputable def normalHermitianPartMatrixSigma
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] :
    NormalHermitianPartJointEigenbasisSubordinateMatrixSigma ι where
  label := fun A _hA => normalHermitianPartEigenLabel A
  label_fintype := by
    intro A hA
    classical
    infer_instance
  idx := fun A _hA p =>
    Fin (Module.finrank ℂ (normalHermitianPartEigenJointSpace A p))
  fintype_sigma := by
    intro A hA
    classical
    infer_instance
  basis := fun A hA => normalHermitianPartEigenCollectedBasis A hA
  eigenPair := fun A _hA p => normalHermitianPartEigenPair A p
  reindexEquiv := fun A hA => normalHermitianPartEigenCollectedEquiv A hA
  mem_joint := by
    intro A hA a
    exact normalHermitianPartEigenCollectedBasis_mem A hA a

/-- Read the two matrix-vector eigenvalue equations from joint eigenspace membership. -/
noncomputable def normalHermitianPartJointEigenbasisOfSubordinate
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (sub : NormalHermitianPartJointEigenbasisSubordinate ι) :
    NormalHermitianPartJointEigenbasis ι where
  basis := sub.basis
  H_eigenvalue := fun A hA j => (sub.eigenPair A hA j).2
  I_eigenvalue := fun A hA j => (sub.eigenPair A hA j).1
  H_eigen := by
    intro A hA j
    exact mulVec_of_toEuclideanLin_eigen (normalHermitianPart A) (sub.basis A hA j)
      (sub.eigenPair A hA j).2 (Module.End.mem_eigenspace_iff.mp (sub.mem_joint A hA j).1)
  I_eigen := by
    intro A hA j
    exact mulVec_of_toEuclideanLin_eigen (normalImagHermitianPart A) (sub.basis A hA j)
      (sub.eigenPair A hA j).1 (Module.End.mem_eigenspace_iff.mp (sub.mem_joint A hA j).2)

/-- Use the columns of a common orthonormal eigenbasis to diagonalize both Hermitian parts. -/
noncomputable def normalHermitianPartOracleOfJointEigenbasis
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (joint : NormalHermitianPartJointEigenbasis ι) :
    NormalHermitianPartSimultaneousDiagonalizationOracle ι where
  Q := fun A hA => matrixOfOrthonormalBasis (joint.basis A hA)
  unitary_Q := fun A hA => matrixOfOrthonormalBasis_unitary (joint.basis A hA)
  diag_H := by
    intro A hA
    exact isDiag_conjugated_of_eigenbasis
      (normalHermitianPart A) (joint.basis A hA) (joint.H_eigenvalue A hA)
      (joint.H_eigen A hA)
  diag_I := by
    intro A hA
    exact isDiag_conjugated_of_eigenbasis
      (normalImagHermitianPart A) (joint.basis A hA) (joint.I_eigenvalue A hA)
      (joint.I_eigen A hA)

/-- Supply the canonical Hermitian parts and their recombination law to the pair diagonalizer. -/
noncomputable def normalHermitianPairOracleOfParts
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (partsOracle : NormalHermitianPartSimultaneousDiagonalizationOracle ι) :
    NormalHermitianPairDiagonalizationOracle ι where
  Hpart := normalHermitianPart
  Ipart := normalImagHermitianPart
  Q := partsOracle.Q
  unitary_Q := partsOracle.unitary_Q
  recombine := by
    intro A _hA
    exact normalHermitian_imag_recombine A
  diag_H := partsOracle.diag_H
  diag_I := partsOracle.diag_I

/-- Recombine the two diagonal conjugates to obtain a unitary diagonalizer for each normal matrix. -/
noncomputable def normalDiagonalizationOracleOfHermitianPair
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (pairOracle : NormalHermitianPairDiagonalizationOracle ι) :
    NormalDiagonalizationOracle ι where
  Q := pairOracle.Q
  unitary_Q := pairOracle.unitary_Q
  diagonalizes := by
    intro A hA
    let Q := pairOracle.Q A hA
    have hEq :
        Qᴴ * A * Q =
          Qᴴ * pairOracle.Hpart A * Q + Complex.I • (Qᴴ * pairOracle.Ipart A * Q) := by
      calc
        Qᴴ * A * Q =
            Qᴴ * (pairOracle.Hpart A + Complex.I • pairOracle.Ipart A) * Q := by
          conv_lhs => rw [pairOracle.recombine A hA]
        _ = Qᴴ * pairOracle.Hpart A * Q + Complex.I • (Qᴴ * pairOracle.Ipart A * Q) := by
          simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hEq]
    exact (pairOracle.diag_H A hA).add ((pairOracle.diag_I A hA).smul Complex.I)

/-- A unitary diagonalizer gives a block-ready conjugate for each normal matrix. -/
noncomputable def normalBlockReadyOracleOfDiagonalization
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (diagOracle : NormalDiagonalizationOracle ι) :
    NormalBlockReadyOracle ι where
  Q := diagOracle.Q
  unitary_Q := diagOracle.unitary_Q
  blockReady := by
    intro A hA
    exact normalBlockReady_of_isDiag ι (diagOracle.diagonalizes A hA)

set_option linter.unnecessarySimpa false in
/-- Extend block-ready similarity from normal inputs to all matrices using the identity on nonnormal inputs. -/
noncomputable def normalSimilarityOracleOfBlockReady
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (blockOracle : NormalBlockReadyOracle ι) :
    NormalSimilarityOracle ι := by
  classical
  refine
    { Q := fun A =>
        if hA : IsNormalMatrix A then blockOracle.Q A hA else 1
      unitary_Q := ?_
      descentReady := ?_ }
  · intro A
    by_cases hA : IsNormalMatrix A
    · simpa [hA] using blockOracle.unitary_Q A hA
    · simpa [hA] using (isUnitaryMatrix_one : IsUnitaryMatrix (1 : Matrix ι ι ℂ))
  · intro A
    by_cases hA : IsNormalMatrix A
    · exact Or.inr (by simpa [hA] using blockOracle.blockReady A hA)
    · left
      intro hNormalSimilar
      exact hA (by simpa [hA] using hNormalSimilar)

/-- Unitary similarity transformation driven by a `NormalSimilarityOracle`. -/
noncomputable def normalUnitarySimilarityTransform
    (ι : Type*) [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    (oracle : NormalSimilarityOracle ι) :
    Transformation (Matrix ι ι ℂ) where
  T := { Q : Matrix ι ι ℂ // IsUnitaryMatrix Q }
  Goal := NormalDescentReady ι
  decGoal := normalBlockReadyDecidable ι
  apply := fun Q A => Q.1ᴴ * A * Q.1
  find := fun A _h => ⟨oracle.Q A, oracle.unitary_Q A⟩
  find_spec := by
    intro A _h
    exact oracle.descentReady A

/-- Reduction to the lower-right head-tail block for matrices that are nonnormal or block ready. -/
noncomputable def normalHeadTailReduction
    (ι : Type*) [Fintype ι] [LinearOrder ι] [Nonempty ι] :
    ReductionMethod ι ι (NormalTailIdx ι) (NormalTailIdx ι) ℂ :=
  SubmatrixMethod
    (headTailEquiv (α := ι))
    (headTailEquiv (α := ι))
    (NormalDescentReady ι)

/--
Normal spectral strategy core parameterized by a family of unitary-similarity
oracles, one for each nonempty finite linearly ordered index type.
-/
noncomputable def normal_strategy_core
    (oracle :
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
        NormalSimilarityOracle ι) :
    SquareStrategyCore ℂ where
  SliceIdx := fun {ι} fι dι oι nι => @NormalTailIdx ι fι oι nι
  sliceFintype := by
    intro ι fι dι oι nι
    infer_instance
  sliceDecEq := by
    intro ι fι dι oι nι
    infer_instance
  sliceLinearOrder := by
    intro ι fι dι oι nι
    infer_instance
  strategy := by
    intro ι fι dι oι nι
    exact
      { transform := normalUnitarySimilarityTransform ι (oracle (ι := ι))
        reduction := normalHeadTailReduction ι
        goal_is_sliceable := rfl
        μ := fun _ => Fintype.card ι
        μ_slice := fun _ => Fintype.card (NormalTailIdx ι)
        μ_mono := by
          intro A t
          simp
        slice_progress := by
          intro A hA
          exact headTail_card_lt (α := ι) }
  μ_eq := by
    intro ι fι dι oι nι A
    rfl
  μ_slice_eq := by
    intro ι fι dι oι nι B
    rfl

end MatDecompFormal.Instances
