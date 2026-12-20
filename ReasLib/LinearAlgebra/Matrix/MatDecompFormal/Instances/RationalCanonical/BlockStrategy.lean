/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Universe
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.ModuleBridge

/-!
# Rational canonical form by cyclic-block descent

A cyclic summand of the polynomial module of a square matrix over a field supplies a
companion head block and a complementary tail. Induction on index cardinality
gives a rational-canonical similarity by removing one whole companion block at a time.
-/

universe u v

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/--
A uniform producer of cyclic companion-block steps for square matrices over
`K` on nonempty finite linearly ordered index types with decidable equality.
-/
structure RationalCanonicalBlockStepOracle
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  step :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [_nonempty : Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalCyclicBlockStepData K ι A

/-- A cyclic companion-block step for a selected summand of the polynomial module
of `A`. The block has the summand's annihilator and its size is the natural
degree of that annihilator, allowing the entire companion block to be removed
in one step. -/
structure RationalCanonicalPolynomialBlockStepData
    (K : Type v) (ι : Type u) [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K)
    (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A)
    (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) where
  step : RationalCanonicalCyclicBlockStepData K ι A
  cyclic_annihilator_eq_selected :
    step.cyclic_annihilator = selected.annihilator
  cyclic_blockSize_eq_selected_natDegree :
    step.cyclic_blockSize = selected.annihilator.natDegree

/-- Construct the cyclic block step from a certificate for the selected summand
and its tail. The step has the selected annihilator and the corresponding block size. -/
noncomputable def RationalCanonicalPolynomialBlockStepData.ofSelectedCertificate
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
    {A : Matrix ι ι K}
    {decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A}
    {selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition}
    (certificate : RationalCanonicalSelectedBlockStepCertificate K ι A decomposition selected) :
    RationalCanonicalPolynomialBlockStepData K ι A decomposition selected where
  step := rationalCanonicalCyclicBlockStepDataOfSelectedCertificate certificate
  cyclic_annihilator_eq_selected := rfl
  cyclic_blockSize_eq_selected_natDegree := rfl

/--
Given the polynomial module of a matrix, its PID decomposition and a selected
cyclic summand, this producer supplies a block step whose annihilator and
size agree with that summand’s annihilator and its natural degree.
-/
structure RationalCanonicalPolynomialBlockBridge
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  stepData :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalPolynomialModuleData K ι A →
          (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) →
            (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) →
              RationalCanonicalPolynomialBlockStepData K ι A decomposition selected

/--
Given the polynomial module of a matrix, its PID decomposition and a selected
cyclic summand, this producer certifies that the head is a companion block for
the selected annihilator and that the split matrix is block diagonal.
-/
structure RationalCanonicalSelectedBlockStepCertificateBridge
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  certificate :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalPolynomialModuleData K ι A →
          (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) →
            (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) →
              RationalCanonicalSelectedBlockStepCertificate K ι A decomposition selected

/--
Given the polynomial module of a matrix, its PID decomposition and a selected
cyclic summand, this producer separately certifies root multiplication on
the head in the power basis and vanishing of both off-diagonal blocks.
-/
structure RationalCanonicalSelectedAlgebraicBlockCertificateBridge
    (K : Type v) [Field K] : Type (max (u + 1) (v + 1)) where
  certificate :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι],
      (A : Matrix ι ι K) →
        RationalCanonicalPolynomialModuleData K ι A →
          (decomposition : RationalCanonicalPolynomialModuleDecompositionData K ι A) →
            (selected : RationalCanonicalSelectedCyclicSummand K ι A decomposition) →
              RationalCanonicalSelectedAlgebraicBlockCertificate K ι A decomposition selected

/--
Over any field, the split basis for a selected cyclic summand represents root
multiplication on the head in the power basis and has zero off-diagonal blocks.
-/
noncomputable def rationalCanonicalSelectedAlgebraicBlockCertificateBridge
    (K : Type v) [Field K] :
    RationalCanonicalSelectedAlgebraicBlockCertificateBridge.{u, v} K where
  certificate := fun _A _data _decomposition selected =>
    rationalCanonicalSelectedAlgebraicBlockCertificate selected

/--
The root-multiplication certificate gives companion form for the selected head,
and the two off-diagonal vanishing certificates give the block-diagonal equation.
-/
noncomputable def rationalCanonicalSelectedBlockStepCertificateBridgeOfAlgebraicBridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalSelectedAlgebraicBlockCertificateBridge.{u, v} K) :
    RationalCanonicalSelectedBlockStepCertificateBridge.{u, v} K where
  certificate := fun A data decomposition selected =>
    rationalCanonicalSelectedBlockStepCertificateOfAlgebraicCertificate
      (bridge.certificate A data decomposition selected)

/--
A producer of companion-head and block-diagonal certificates gives cyclic
steps with the selected annihilator and its natural degree as block size.
-/
noncomputable def rationalCanonicalPolynomialBlockBridgeOfSelectedCertificateBridge
    {K : Type v} [Field K]
    (bridge : RationalCanonicalSelectedBlockStepCertificateBridge.{u, v} K) :
    RationalCanonicalPolynomialBlockBridge.{u, v} K where
  stepData := fun A data decomposition selected =>
    RationalCanonicalPolynomialBlockStepData.ofSelectedCertificate
      (bridge.certificate A data decomposition selected)

/--
Over any field, a selected cyclic summand of the matrix polynomial module
gives a companion-block step with its annihilator and natural degree.
-/
noncomputable def rationalCanonicalPolynomialBlockBridge
    (K : Type v) [Field K] :
    RationalCanonicalPolynomialBlockBridge.{u, v} K :=
  rationalCanonicalPolynomialBlockBridgeOfSelectedCertificateBridge
    (rationalCanonicalSelectedBlockStepCertificateBridgeOfAlgebraicBridge
      (rationalCanonicalSelectedAlgebraicBlockCertificateBridge (K := K)))

/--
The supplied summand selector and block producer give a cyclic step for each
positive-dimensional matrix by decomposing its polynomial module.
-/
noncomputable def rationalCanonicalBlockStepOracleOfPolynomialBlockBridge
    {K : Type v} [Field K]
    (selectionBridge : RationalCanonicalSelectedCyclicSummandBridge.{u, v} K)
    (bridge : RationalCanonicalPolynomialBlockBridge.{u, v} K) :
    RationalCanonicalBlockStepOracle.{u, v} K where
  step := fun A =>
    let data := rationalCanonicalPolynomialModuleData A
    let decomposition := rationalCanonicalPolynomialModuleDecompositionData A data
    let selected := selectionBridge.select A data decomposition
    (bridge.stepData A data decomposition selected).step

/-- The oracle’s cyclic step for a square matrix of positive index cardinality. -/
noncomputable def rationalCanonicalBlockStep
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    (x_sub : PosSquareUniverse K) :
    RationalCanonicalCyclicBlockStepData K x_sub.1.ι x_sub.1.A :=
  oracle.step (_nonempty := posSquareUniverse_nonempty x_sub) x_sub.1.A

/-- The similar matrix `Pinv * A * P` specified by the oracle’s cyclic step. -/
noncomputable def rationalCanonicalBlockStepMatrix
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    (x_sub : PosSquareUniverse K) :
    Matrix x_sub.1.ι x_sub.1.ι K :=
  let step := rationalCanonicalBlockStep oracle x_sub
  step.Pinv * x_sub.1.A * step.P

/--
In an RCF cyclic block step, the selected head block characteristic polynomial
divides the characteristic polynomial of the current matrix.

The block equation gives the tail characteristic polynomial as the
complementary factor, and conjugation by the supplied two-sided inverse
preserves the input characteristic polynomial.
-/
theorem rationalCanonicalBlockStep_head_charpoly_dvd_charpoly
    {K : Type u} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, u} K)
    (x_sub : PosSquareUniverse K) :
    let step := rationalCanonicalBlockStep oracle x_sub
    step.head.charpoly ∣ x_sub.1.A.charpoly := by
  classical
  let step := rationalCanonicalBlockStep oracle x_sub
  let B : Matrix x_sub.1.ι x_sub.1.ι K := step.Pinv * x_sub.1.A * step.P
  have hcharB : B.charpoly = x_sub.1.A.charpoly := by
    calc
      B.charpoly = (step.P * (step.Pinv * x_sub.1.A)).charpoly :=
        Matrix.charpoly_mul_comm (step.Pinv * x_sub.1.A) step.P
      _ = x_sub.1.A.charpoly := by
        rw [← Matrix.mul_assoc, step.inverse_P.2, Matrix.one_mul]
  have hcharReindex :
      (Matrix.reindex step.splitIndex step.splitIndex B).charpoly = B.charpoly := by
    exact Matrix.charpoly_reindex step.splitIndex B
  have hcharBlock :
      (rationalCanonicalBlockDiagLex step.head step.tail).charpoly =
        step.head.charpoly * step.tail.charpoly := by
    calc
      (rationalCanonicalBlockDiagLex step.head step.tail).charpoly =
          (Matrix.fromBlocks step.head 0 0 step.tail :
            Matrix (step.blockIdx ⊕ step.tailIdx) (step.blockIdx ⊕ step.tailIdx) K).charpoly := by
        simpa [rationalCanonicalBlockDiagLex] using
          Matrix.charpoly_reindex
            (sumToLexEquiv step.blockIdx step.tailIdx)
            (Matrix.fromBlocks step.head 0 0 step.tail :
              Matrix (step.blockIdx ⊕ step.tailIdx) (step.blockIdx ⊕ step.tailIdx) K)
      _ = step.head.charpoly * step.tail.charpoly := by
        simp
  have hprod : step.head.charpoly * step.tail.charpoly = x_sub.1.A.charpoly := by
    rw [← hcharBlock, ← step.block_eq, hcharReindex, hcharB]
  exact ⟨step.tail.charpoly, hprod.symm⟩

/--
The transformed matrix on the original positive index type, with its stored
finite enumeration, decidable equality and linear order.
-/
noncomputable def rationalCanonicalBlockStepUniverse
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    (x_sub : PosSquareUniverse K) : PosSquareUniverse K :=
  ⟨SquareUniverse.ofMatrixWith
    x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
    (rationalCanonicalBlockStepMatrix oracle x_sub), x_sub.2⟩

/--
The complementary tail matrix from the cyclic step, with its stored index
structures. The tail index may be empty.
-/
noncomputable def rationalCanonicalBlockSliceUniverse
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    (x_sub : PosSquareUniverse K) : SquareUniverse K :=
  let step := rationalCanonicalBlockStep oracle x_sub
  SquareUniverse.ofMatrixWith
    step.fintype_tailIdx step.decEq_tailIdx step.linearOrder_tailIdx step.tail

/--
A state is reachable in one cyclic step exactly when it equals the specified
transformed state of the input.
-/
noncomputable def rationalCanonicalBlockR
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    (y_sub x_sub : PosSquareUniverse K) : Prop :=
  y_sub = rationalCanonicalBlockStepUniverse oracle x_sub

/-- Every positive-dimensional input is slicable for a supplied cyclic-step oracle. -/
def rationalCanonicalBlockIsSliceable
    {K : Type v} [Field K]
    (_oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    (_x_sub : PosSquareUniverse K) : Prop :=
  True

/--
The reachability relation, slicability predicate and tail slice determined by
a cyclic-step oracle.
-/
noncomputable def rationalCanonicalBlockSliceData
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K) :
    SquareSliceData K where
  r_sub := rationalCanonicalBlockR oracle
  IsSliceable_sub := rationalCanonicalBlockIsSliceable oracle
  slice_sub := fun x_sub _ => rationalCanonicalBlockSliceUniverse oracle x_sub

/--
The transformed matrix is similar to the original matrix, so rational-canonical
existence transports backward along the oracle similarity.
-/
theorem rationalCanonicalBlock_transport
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K) :
    SquareTransportType RationalCanonical_P
      (rationalCanonicalBlockSliceData oracle) := by
  intro x_sub y_sub h_r hP
  subst y_sub
  dsimp [RationalCanonical_P] at hP ⊢
  let step := rationalCanonicalBlockStep oracle x_sub
  exact @rationalCanonical_transport_similarity K x_sub.1.ι _
    x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
    step.P step.Pinv x_sub.1.A
    (step.Pinv * x_sub.1.A * step.P)
    step.inverse_P rfl hP

/--
If the complementary tail has a rational-canonical similarity, adjoining
the companion head and transporting along the cyclic step gives one for
the input matrix.
-/
theorem rationalCanonicalBlock_lift
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K) :
    SquareLiftType RationalCanonical_P
      (rationalCanonicalBlockSliceData oracle) := by
  intro x_sub _ hTail
  dsimp [RationalCanonical_P] at hTail ⊢
  let step := rationalCanonicalBlockStep oracle x_sub
  have hHeadRC : IsRationalCanonicalMatrix step.head :=
    isRationalCanonicalMatrix_singleCompanion
      step.head step.cyclic_annihilator step.head_companion
  have hBlock :
      HasRationalCanonical
        (rationalCanonicalBlockDiagLex step.head step.tail) :=
    hasRationalCanonical_blockDiag_lex step.head step.tail
      (hasRationalCanonical_of_isRationalCanonicalMatrix hHeadRC) hTail
  have hReindexed :
      HasRationalCanonical
        (Matrix.reindex step.splitIndex step.splitIndex
          (step.Pinv * x_sub.1.A * step.P)) := by
    rw [step.block_eq]
    exact hBlock
  have hBack :=
    hasRationalCanonical_reindex (e := step.splitIndex.symm) hReindexed
  have hTransformed :
      HasRationalCanonical (step.Pinv * x_sub.1.A * step.P) := by
    simpa [step, reindex_reindex] using hBack
  exact rationalCanonical_transport_similarity
    step.P step.Pinv x_sub.1.A (step.Pinv * x_sub.1.A * step.P)
    step.inverse_P rfl hTransformed

/--
Rational-canonical similarity transports back from the prescribed transformed
matrix and lifts from the complementary tail.
-/
noncomputable def rationalCanonicalBlockProofData
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K) :
    SquareProofData RationalCanonical_P
      (rationalCanonicalBlockSliceData oracle) where
  transport_sub := rationalCanonicalBlock_transport oracle
  lift_from_slice_sub := rationalCanonicalBlock_lift oracle

/--
The prescribed transformed state is reachable and its tail has strictly
smaller index cardinality than the input, since the head has positive size.
-/
noncomputable def rationalCanonicalBlockReach
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K) :
    ∀ (x_sub : PosSquareUniverse K),
      squareSubtypeμ (x_sub : SquareUniverse K) > squareSubtypeμBase →
        SquareReachType (rationalCanonicalBlockSliceData oracle) x_sub := by
  intro x_sub _hgt
  let y_sub := rationalCanonicalBlockStepUniverse oracle x_sub
  refine ⟨y_sub, trivial, ?_, ?_⟩
  · rfl
  · let step := rationalCanonicalBlockStep oracle y_sub
    have hslice_card :
        squareSubtypeμ
            ((rationalCanonicalBlockSliceData oracle).slice_sub y_sub trivial) =
          Fintype.card step.tailIdx := by
      rfl
    have hsplit :
        Fintype.card y_sub.1.ι = Fintype.card step.blockIdx + Fintype.card step.tailIdx := by
      simpa [Fintype.card_lex] using (Fintype.card_congr step.splitIndex)
    have hblock_pos : 0 < Fintype.card step.blockIdx := by
      rw [step.block_card_eq]
      exact step.cyclic_blockSize_pos
    have hy_card : Fintype.card y_sub.1.ι = Fintype.card x_sub.1.ι := by
      rfl
    rw [hslice_card]
    change Fintype.card step.tailIdx < Fintype.card x_sub.1.ι
    omega

/--
Induction by index cardinality for rational-canonical similarity, with the
empty matrix as base and the complement of a full companion block as slice.
-/
noncomputable def rationalCanonical_block_framework_inst
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstance
    RationalCanonical_P
    rationalCanonical_base_univ
    (rationalCanonicalBlockSliceData oracle)
    (rationalCanonicalBlockReach oracle)
    (rationalCanonicalBlockProofData oracle)

/--
Given a uniform cyclic-step oracle, every square matrix over `K` is similar
to a matrix that becomes block diagonal after reindexing, with companion
blocks of monic polynomials of positive degree.
-/
theorem exists_rational_canonical_matrix_block_framework
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A := by
  have hP :
      (rationalCanonical_block_framework_inst oracle).P
        (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := rationalCanonical_block_framework_inst oracle) A
  exact hP

/--
Given a cyclic-step oracle, there exist two-sided inverse similarity matrices
`P` and `Pinv`, a matrix `C` with explicit monic positive-degree companion-block
data, and an equality `A = P * C * Pinv`. The proposition also includes
`"cyclic-block-framework" = "cyclic-block-framework"`.
-/
theorem rationalCanonicalBlockData_block_framework
    {K : Type v} [Field K]
    (oracle : RationalCanonicalBlockStepOracle.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    RationalCanonicalBridgeBlockData "cyclic-block-framework" A :=
  rationalCanonicalBridgeBlockData_of_blockData "cyclic-block-framework"
    (rationalCanonicalBlockData_of_hasRationalCanonical
      (exists_rational_canonical_matrix_block_framework oracle A))

/--
Given a polynomial-module summand selector and block producer, every square
matrix over `K` is similar to a matrix that becomes block diagonal after
reindexing, with companion blocks of monic polynomials of positive degree.
-/
theorem exists_rational_canonical_matrix_polynomial_block_bridge
    {K : Type v} [Field K]
    (selectionBridge : RationalCanonicalSelectedCyclicSummandBridge.{u, v} K)
    (bridge : RationalCanonicalPolynomialBlockBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A :=
  exists_rational_canonical_matrix_block_framework
    (rationalCanonicalBlockStepOracleOfPolynomialBlockBridge selectionBridge bridge) A

/--
Given a polynomial-module summand selector and block producer, there exist
two-sided inverse similarity matrices `P` and `Pinv`, a matrix `C` with explicit
monic positive-degree companion-block data, and an equality `A = P * C * Pinv`.
The proposition also includes `"polynomial-block-bridge" = "polynomial-block-bridge"`.
-/
theorem rationalCanonicalBlockData_polynomial_block_bridge
    {K : Type v} [Field K]
    (selectionBridge : RationalCanonicalSelectedCyclicSummandBridge.{u, v} K)
    (bridge : RationalCanonicalPolynomialBlockBridge.{u, v} K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    RationalCanonicalBridgeBlockData "polynomial-block-bridge" A :=
  rationalCanonicalBridgeBlockData_of_blockData "polynomial-block-bridge"
    (rationalCanonicalBlockData_of_hasRationalCanonical
      (exists_rational_canonical_matrix_polynomial_block_bridge
        selectionBridge bridge A))

/--
For any square matrix `A` over a field, there exist two-sided inverse matrices
`P` and `Pinv` and a matrix `C` with `A = P * C * Pinv`, together with block data
exhibiting `C` after reindexing as a block diagonal of companion matrices
of monic polynomials of positive degree.
-/
theorem rationalCanonicalBlockData
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    RationalCanonicalBlockData A :=
  rationalCanonicalBlockData_of_bridgeBlockData
    (rationalCanonicalBlockData_polynomial_block_bridge
      (rationalCanonicalSelectedCyclicSummandBridgeOfEffectiveIndexBridge
        (rationalCanonicalEffectiveSummandIndexBridge K))
      (rationalCanonicalPolynomialBlockBridge K)
      A)

/--
Every square matrix over a field is similar to a matrix that becomes block
diagonal after reindexing, with companion blocks of monic polynomials of
positive degree.
-/
theorem exists_rational_canonical_matrix
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasRationalCanonical A :=
  hasRationalCanonical_of_blockData (rationalCanonicalBlockData A)

/--
For any square matrix `A` over a field, there exist two-sided inverse matrices
`P` and `Pinv` and a matrix `C` with explicit monic positive-degree companion-block
data and `A = P * C * Pinv`. The proposition also includes
`"public-polynomial-block-bridge" = "public-polynomial-block-bridge"`.
-/
theorem rationalCanonicalBridgeBlockData
    {K : Type v} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    RationalCanonicalBridgeBlockData "public-polynomial-block-bridge" A :=
  rationalCanonicalBridgeBlockData_of_blockData "public-polynomial-block-bridge"
    (rationalCanonicalBlockData A)

/--
Given a polynomial-module summand selector and block producer, an endomorphism
of a finite-dimensional `K`-module `V` admits a basis indexed by
`ULift (Fin (Module.finrank K V))` in which its matrix is similar to a block
diagonal of companion matrices of monic polynomials of positive degree,
up to reindexing.
-/
theorem exists_rational_canonical_form_polynomial_block_bridge
    {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]
    (selectionBridge : RationalCanonicalSelectedCyclicSummandBridge.{u, v} K)
    (bridge : RationalCanonicalPolynomialBlockBridge.{u, v} K)
    (T : V →ₗ[K] V) :
    ∃ b : Module.Basis (ULift.{u, 0} (Fin (Module.finrank K V))) K V,
      HasRationalCanonical
        (K := K) (ι := ULift.{u, 0} (Fin (Module.finrank K V)))
        (LinearMap.toMatrix b b T) := by
  classical
  let b : Module.Basis (ULift.{u, 0} (Fin (Module.finrank K V))) K V :=
    (Module.finBasis K V).reindex Equiv.ulift.symm
  exact ⟨b, exists_rational_canonical_matrix_polynomial_block_bridge
    (K := K) (ι := ULift.{u, 0} (Fin (Module.finrank K V)))
    selectionBridge bridge
    (LinearMap.toMatrix b b T)⟩

/--
An endomorphism of a finite-dimensional module `V` over a field `K` admits a
basis indexed by `ULift (Fin (Module.finrank K V))` in which its matrix is
similar to a block diagonal of companion matrices of monic polynomials of
positive degree, up to reindexing.
-/
theorem exists_rational_canonical_form
    {K : Type v} {V : Type u} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V]
    (T : V →ₗ[K] V) :
    ∃ b : Module.Basis (ULift.{u, 0} (Fin (Module.finrank K V))) K V,
      HasRationalCanonical
        (K := K) (ι := ULift.{u, 0} (Fin (Module.finrank K V)))
        (LinearMap.toMatrix b b T) := by
  classical
  let b : Module.Basis (ULift.{u, 0} (Fin (Module.finrank K V))) K V :=
    (Module.finBasis K V).reindex Equiv.ulift.symm
  exact ⟨b, exists_rational_canonical_matrix
    (K := K) (ι := ULift.{u, 0} (Fin (Module.finrank K V)))
    (LinearMap.toMatrix b b T)⟩

end MatDecompFormal.Instances
