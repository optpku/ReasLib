/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.Universe
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Framework.DecompositionDriver
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Generalized
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.Strategy
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.GeneralizedCompanion
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.BlockStrategy

/-!
# Generalized Jordan Existence: Framework Layer

This file provides the dependent block-descent assembly for generalized Jordan
form, including the concrete RCF-backed block driver.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open MatDecompFormal.Framework

/-- The matrix in a square universe object is similar to a generalized Jordan matrix. -/
def GeneralizedJordan_P {K : Type u} [Field K] (x : SquareUniverse K) : Prop :=
  HasGeneralizedJordanMatrix x.A

/-- A square object with no positive-dimensional representative or with dimension at most
the base dimension has a generalized Jordan similarity. -/
theorem generalized_jordan_base_univ
    {K : Type u} [Field K] (x : SquareUniverse K) :
    ((∀ (x_sub : PosSquareUniverse K), (x_sub : SquareUniverse K) ≠ x) ∨
      squareSubtypeμ x ≤ squareSubtypeμBase) →
      GeneralizedJordan_P x := by
  intro hx
  have hzero : Fintype.card x.ι = 0 :=
    squareSubtypeBaseDimEqZero x hx
  exact @base_generalized_jordan_empty K x.ι inferInstance
    x.fintype_ι x.decEq_ι x.linOrder_ι (Fintype.card_eq_zero_iff.mp hzero) x.A

/-- A reindexing into a block diagonal matrix with a nonempty head that is similar to
a generalized Jordan matrix and a complementary tail. -/
structure GeneralizedJordanBlockStepReady
    (K : Type u) (ι : Type u) [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (β γ : Type u) [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    (A : Matrix ι ι K) where
  e : ι ≃ β ⊕ₗ γ
  head : Matrix β β K
  head_hasGeneralizedJordan : HasGeneralizedJordanMatrix head
  head_nonempty : Nonempty β
  block_eq :
    Matrix.reindex e e A =
      jordanBlockDiagLex head (jordanBlockSlice e A)

/-- The complementary block of a generalized Jordan split has strictly smaller index
cardinality because the head index is nonempty. -/
theorem generalized_jordan_block_slice_card_lt
    {K : Type u} {ι β γ : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    {A : Matrix ι ι K}
    (ready : GeneralizedJordanBlockStepReady K ι β γ A) :
    Fintype.card γ < Fintype.card ι := by
  have hcard : Fintype.card ι = Fintype.card (β ⊕ₗ γ) :=
    Fintype.card_congr ready.e
  have hβpos : 0 < Fintype.card β :=
    Fintype.card_pos_iff.mpr ready.head_nonempty
  rw [hcard, Fintype.card_lex, Fintype.card_sum]
  omega

/-- The lower-right block of the matrix after the head-tail reindexing. -/
noncomputable def GeneralizedJordanBlockStepReady.tail
    {K : Type u} {ι β γ : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    {A : Matrix ι ι K}
    (ready : GeneralizedJordanBlockStepReady K ι β γ A) : Matrix γ γ K :=
  jordanBlockSlice ready.e A

/-- If the complementary block also has a generalized Jordan similarity, then the
original matrix does as well. -/
theorem generalized_jordan_lift_of_blockStepReady
    {K : Type u} {ι β γ : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    [Fintype β] [DecidableEq β] [LinearOrder β]
    [Fintype γ] [DecidableEq γ] [LinearOrder γ]
    {A : Matrix ι ι K}
    (ready : GeneralizedJordanBlockStepReady K ι β γ A)
    (hTail : HasGeneralizedJordanMatrix (jordanBlockSlice ready.e A)) :
    HasGeneralizedJordanMatrix A := by
  have hBlock :
      HasGeneralizedJordanMatrix
        (jordanBlockDiagLex ready.head (jordanBlockSlice ready.e A)) :=
    hasGeneralizedJordanMatrix_blockDiag_lex ready.head
      (jordanBlockSlice ready.e A)
      ready.head_hasGeneralizedJordan
      hTail
  have hReindexed :
      HasGeneralizedJordanMatrix (Matrix.reindex ready.e ready.e A) := by
    rw [ready.block_eq]
    exact hBlock
  have hBack := hasGeneralizedJordanMatrix_reindex (e := ready.e.symm) hReindexed
  simpa [reindex_reindex] using hBack

/-- A generalized Jordan block split of a positive-dimensional matrix with the finite
enumerations, decidable equalities, and linear orders of both block indices. -/
structure GeneralizedJordanBlockSliceWitness
    {K : Type u} [Field K] (x_sub : PosSquareUniverse K) where
  β : Type u
  fintype_β : Fintype β
  decEq_β : DecidableEq β
  linOrder_β : LinearOrder β
  γ : Type u
  fintype_γ : Fintype γ
  decEq_γ : DecidableEq γ
  linOrder_γ : LinearOrder γ
  ready :
    @GeneralizedJordanBlockStepReady K x_sub.1.ι inferInstance
      x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
      β γ fintype_β decEq_β linOrder_β fintype_γ decEq_γ linOrder_γ x_sub.1.A

/-- Package the complementary block with the index structures recorded in the split. -/
noncomputable def GeneralizedJordanBlockSliceWitness.slice
    {K : Type u} [Field K] {x_sub : PosSquareUniverse K}
    (w : GeneralizedJordanBlockSliceWitness x_sub) :
    SquareUniverse K :=
  SquareUniverse.ofMatrixWith
    w.fintype_γ w.decEq_γ w.linOrder_γ
    (@GeneralizedJordanBlockStepReady.tail K x_sub.1.ι w.β w.γ inferInstance
      x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
      w.fintype_β w.decEq_β w.linOrder_β w.fintype_γ w.decEq_γ w.linOrder_γ
      x_sub.1.A w.ready)

/-- An invertible conjugation of a positive-dimensional matrix and a generalized
Jordan block split of the conjugate. -/
structure GeneralizedJordanBlockDriverStepData
    {K : Type u} [Field K] (x_sub : PosSquareUniverse K) where
  B : Matrix x_sub.1.ι x_sub.1.ι K
  P : Matrix x_sub.1.ι x_sub.1.ι K
  invertible_P : InvertibleMatrix P
  B_eq : B = P⁻¹ * x_sub.1.A * P
  witness :
    GeneralizedJordanBlockSliceWitness
      (⟨SquareUniverse.ofMatrix B, x_sub.2⟩ : PosSquareUniverse K)

/-- The conjugate matrix packaged on the original positive-dimensional index. -/
noncomputable def GeneralizedJordanBlockDriverStepData.target
    {K : Type u} [Field K] {x_sub : PosSquareUniverse K}
    (data : GeneralizedJordanBlockDriverStepData x_sub) :
    PosSquareUniverse K :=
  ⟨SquareUniverse.ofMatrix data.B, x_sub.2⟩

/-- A choice of invertible conjugation and generalized Jordan split for every
positive-dimensional square universe object. -/
structure GeneralizedJordanBlockDriverBridge
    (K : Type u) [Field K] : Type (u + 1) where
  step : ∀ (x_sub : PosSquareUniverse K),
    GeneralizedJordanBlockDriverStepData x_sub

/-- Reachability by a conjugation step and the complementary slice chosen from a
witness that the conjugate admits a generalized Jordan block split. -/
noncomputable def generalized_jordan_sliceData
    (K : Type u) [Field K] :
    SquareSliceData K where
  r_sub := fun y_sub x_sub =>
    ∃ data : GeneralizedJordanBlockDriverStepData x_sub, y_sub = data.target
  IsSliceable_sub := fun y_sub =>
    Nonempty (GeneralizedJordanBlockSliceWitness y_sub)
  slice_sub := fun _y_sub hy =>
    let w := Classical.choice hy
    w.slice

/-- A block driver supplies a reachable conjugate whose chosen complementary slice
has smaller dimension than the input. -/
noncomputable def generalized_jordan_reach
    (K : Type u) [Field K]
    (bridge : GeneralizedJordanBlockDriverBridge K) :
    ∀ (x_sub : PosSquareUniverse K),
      squareSubtypeμ (x_sub : SquareUniverse K) > squareSubtypeμBase →
        SquareReachType (generalized_jordan_sliceData K) x_sub := by
  intro x_sub _hgt
  let data := bridge.step x_sub
  let y_sub : PosSquareUniverse K := data.target
  have hySlice : (generalized_jordan_sliceData K).IsSliceable_sub y_sub := by
    exact ⟨data.witness⟩
  refine ⟨y_sub, hySlice, ?_, ?_⟩
  · refine ⟨data, ?_⟩
    rfl
  · let w : GeneralizedJordanBlockSliceWitness y_sub := Classical.choice hySlice
    exact @generalized_jordan_block_slice_card_lt K y_sub.1.ι w.β w.γ inferInstance
      y_sub.1.fintype_ι y_sub.1.decEq_ι y_sub.1.linOrder_ι
      w.fintype_β w.decEq_β w.linOrder_β w.fintype_γ w.decEq_γ w.linOrder_γ
      y_sub.1.A w.ready

/-- Generalized Jordan similarity transports back along the conjugation and lifts
from the chosen complementary block to the conjugate. -/
noncomputable def generalized_jordan_proofData
    (K : Type u) [Field K] :
    SquareProofData GeneralizedJordan_P (generalized_jordan_sliceData K) where
  transport_sub := by
    intro x_sub y_sub hrel hPy
    rcases hrel with ⟨data, hy⟩
    have hGeneralizedB : HasGeneralizedJordanMatrix data.B := by
      have hPy' : GeneralizedJordan_P (SquareUniverse.ofMatrix data.B) := by
        simpa [hy, GeneralizedJordanBlockDriverStepData.target] using hPy
      exact hPy'
    rcases hGeneralizedB with ⟨S, J, hS, hJ, hBJ⟩
    refine ⟨data.P * S, J, data.invertible_P.mul hS, hJ, ?_⟩
    have hPdet : IsUnit data.P.det := (Matrix.isUnit_iff_isUnit_det data.P).mp data.invertible_P
    calc
      x_sub.1.A = data.P * data.B * data.P⁻¹ := by
        calc
          x_sub.1.A = (data.P * data.P⁻¹) * x_sub.1.A * (data.P * data.P⁻¹) := by
            rw [Matrix.mul_nonsing_inv data.P hPdet, Matrix.one_mul, Matrix.mul_one]
          _ = data.P * data.B * data.P⁻¹ := by
            rw [data.B_eq]
            simp only [Matrix.mul_assoc]
      _ = data.P * (S * J * S⁻¹) * data.P⁻¹ := by
        rw [hBJ]
      _ = (data.P * S) * J * (data.P * S)⁻¹ := by
        rw [Matrix.mul_inv_rev]
        simp [Matrix.mul_assoc]
  lift_from_slice_sub := by
    intro y_sub hy hSlice
    let w : GeneralizedJordanBlockSliceWitness y_sub := Classical.choice hy
    exact @generalized_jordan_lift_of_blockStepReady K y_sub.1.ι w.β w.γ inferInstance
      y_sub.1.fintype_ι y_sub.1.decEq_ι y_sub.1.linOrder_ι
      w.fintype_β w.decEq_β w.linOrder_β w.fintype_γ w.decEq_γ w.linOrder_γ
      y_sub.1.A w.ready hSlice

/-- Induction for generalized Jordan similarity using the empty base case and
the smaller complementary slices provided by a block driver. -/
noncomputable def generalized_jordan_framework_inst
    (K : Type u) [Field K]
    (bridge : GeneralizedJordanBlockDriverBridge K) :
    SquareSubtypeInductionInstance K :=
  mkSquareSubtypeInductionInstance
    GeneralizedJordan_P
    generalized_jordan_base_univ
    (generalized_jordan_sliceData K)
    (generalized_jordan_reach K bridge)
    (generalized_jordan_proofData K)

/--
Given a block driver on positive-dimensional inputs, every finite square matrix
`A` over the field has a generalized Jordan similarity `A = P * J * P⁻¹`.
-/
theorem exists_generalized_jordan_matrix_framework_bridge
    {K : Type u} [Field K]
    (bridge : GeneralizedJordanBlockDriverBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasGeneralizedJordanMatrix A := by
  have hP :
      (generalized_jordan_framework_inst K bridge).P
        (SquareUniverse.ofMatrix A) :=
    SquareSubtypeInductionInstance.prove_for_matrix
      (inst := generalized_jordan_framework_inst K bridge) A
  exact hP

/--
Given a generalized Jordan block driver, there exist an invertible `P` and a
matrix `J` with `A = P * J * P⁻¹` and generalized Jordan block data for `J`.
-/
theorem generalizedJordanBlockData_framework_bridge
    {K : Type u} [Field K]
    (bridge : GeneralizedJordanBlockDriverBridge K)
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    GeneralizedJordanBlockWitnessData A :=
  generalizedJordanBlockData_of_hasGeneralizedJordanMatrix
    (exists_generalized_jordan_matrix_framework_bridge bridge A)

/--
The cyclic prime-power block of a rational canonical step supplies a generalized
Jordan split of the conjugate, with the same head and tail index structures.
-/
noncomputable def generalizedJordanRCFBlockSliceWitness
    {K : Type u} [Field K]
    (x_sub : PosSquareUniverse K)
    (_data : RationalCanonicalPolynomialModuleData K x_sub.1.ι x_sub.1.A)
    (decomposition :
      RationalCanonicalPolynomialModuleDecompositionData K x_sub.1.ι x_sub.1.A)
    (selected :
      RationalCanonicalSelectedCyclicSummand K x_sub.1.ι x_sub.1.A decomposition)
    (stepData :
      RationalCanonicalPolynomialBlockStepData K x_sub.1.ι x_sub.1.A
        decomposition selected) :
    GeneralizedJordanBlockSliceWitness
      (⟨SquareUniverse.ofMatrix
          (stepData.step.Pinv * x_sub.1.A * stepData.step.P),
        x_sub.2⟩ : PosSquareUniverse K) := by
  classical
  let step := stepData.step
  have hHeadGeneralized :
      @HasGeneralizedJordanMatrix K step.blockIdx inferInstance
        step.fintype_blockIdx step.decEq_blockIdx step.linearOrder_blockIdx step.head := by
    have hcomp :
        SingleCompanionBlockForm step.head
          (selected.cyclic_factor ^ decomposition.exponent selected.selected) := by
      have hann : step.cyclic_annihilator =
          selected.cyclic_factor ^ decomposition.exponent selected.selected := by
        calc
          step.cyclic_annihilator = selected.annihilator := stepData.cyclic_annihilator_eq_selected
          _ = selected.cyclic_factor ^ decomposition.exponent selected.selected :=
            selected.annihilator_eq
      simpa [hann] using step.head_companion
    exact @companion_power_hasGeneralizedJordan K step.blockIdx inferInstance
      step.fintype_blockIdx step.decEq_blockIdx step.linearOrder_blockIdx
      step.head selected.cyclic_factor
      (decomposition.exponent selected.selected)
      selected.cyclic_factor_monic
      ((selected.cyclic_factor_associated.irreducible_iff).mpr
        (decomposition.prime_irreducible selected.selected))
      selected.exponent_pos
      hcomp
  have hReady :
      @GeneralizedJordanBlockStepReady K x_sub.1.ι inferInstance
        x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι
        step.blockIdx step.tailIdx
        step.fintype_blockIdx step.decEq_blockIdx step.linearOrder_blockIdx
        step.fintype_tailIdx step.decEq_tailIdx step.linearOrder_tailIdx
        (step.Pinv * x_sub.1.A * step.P) := by
    refine {
      e := step.splitIndex
      head := step.head
      head_hasGeneralizedJordan := hHeadGeneralized
      head_nonempty := ?_
      block_eq := ?_
    }
    · exact Fintype.card_pos_iff.mp (by
        rw [step.block_card_eq]
        exact step.cyclic_blockSize_pos)
    · have hblock :
          Matrix.reindex step.splitIndex step.splitIndex
              (step.Pinv * x_sub.1.A * step.P) =
            jordanBlockDiagLex step.head step.tail := by
        simpa [rationalCanonicalBlockDiagLex, jordanBlockDiagLex] using
          step.block_eq
      have htail :
          jordanBlockSlice step.splitIndex
              (step.Pinv * x_sub.1.A * step.P) = step.tail := by
        unfold jordanBlockSlice
        rw [hblock]
        ext i j
        change (Matrix.fromBlocks step.head 0 0 step.tail) (Sum.inr i) (Sum.inr j) =
          step.tail i j
        rfl
      rw [htail]
      exact hblock
  exact {
    β := step.blockIdx
    fintype_β := step.fintype_blockIdx
    decEq_β := step.decEq_blockIdx
    linOrder_β := step.linearOrder_blockIdx
    γ := step.tailIdx
    fintype_γ := step.fintype_tailIdx
    decEq_γ := step.decEq_tailIdx
    linOrder_γ := step.linearOrder_tailIdx
    ready := hReady
  }

/-- Select a cyclic prime-power summand of the polynomial module of a positive-dimensional
matrix and use its rational canonical step for the generalized Jordan conjugation and split. -/
noncomputable def generalizedJordanRCFBlockDriverStepData
    {K : Type u} [Field K]
    (x_sub : PosSquareUniverse K) :
    GeneralizedJordanBlockDriverStepData x_sub := by
  classical
  let data := rationalCanonicalPolynomialModuleData x_sub.1.A
  let decomposition :=
    rationalCanonicalPolynomialModuleDecompositionData x_sub.1.A data
  let nonempty := posSquareUniverse_nonempty x_sub
  let summandBridge := rationalCanonicalSelectedCyclicSummandBridgeOfEffectiveIndexBridge
    (rationalCanonicalEffectiveSummandIndexBridge K)
  let selected :=
    @RationalCanonicalSelectedCyclicSummandBridge.select K inferInstance summandBridge x_sub.1.ι
      x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι nonempty x_sub.1.A data decomposition
  let stepData :=
    @RationalCanonicalPolynomialBlockBridge.stepData K inferInstance
      (rationalCanonicalPolynomialBlockBridge K) x_sub.1.ι
      x_sub.1.fintype_ι x_sub.1.decEq_ι x_sub.1.linOrder_ι nonempty x_sub.1.A
      data decomposition selected
  exact {
    B := stepData.step.Pinv * x_sub.1.A * stepData.step.P
    P := stepData.step.P
    invertible_P := by
      exact ⟨⟨stepData.step.P, stepData.step.Pinv,
        stepData.step.inverse_P.2, stepData.step.inverse_P.1⟩, rfl⟩
    B_eq := by
      have hPinv : stepData.step.P⁻¹ = stepData.step.Pinv :=
        Matrix.inv_eq_left_inv stepData.step.inverse_P.1
      simp [hPinv]
    witness :=
      generalizedJordanRCFBlockSliceWitness x_sub
        data decomposition selected stepData
  }

/-- A generalized Jordan block driver over any field, using rational canonical
prime-power block steps. -/
noncomputable def generalizedJordanRCFBlockDriverBridge
    (K : Type u) [Field K] :
    GeneralizedJordanBlockDriverBridge K where
  step := generalizedJordanRCFBlockDriverStepData

/--
Every finite square matrix over a field is similar to a generalized Jordan matrix
with blocks for positive powers of monic irreducible polynomials.
-/
theorem exists_generalized_jordan_matrix
    {K : Type u} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    HasGeneralizedJordanMatrix A :=
  exists_generalized_jordan_matrix_framework_bridge
    (generalizedJordanRCFBlockDriverBridge K) A

/--
For every finite square matrix `A` over a field, there exist an invertible `P` and a
matrix `J` with `A = P * J * P⁻¹` and generalized Jordan block data for `J`.
-/
theorem generalizedJordanBlockData
    {K : Type u} [Field K]
    {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) :
    GeneralizedJordanBlockWitnessData A :=
  generalizedJordanBlockData_framework_bridge
    (generalizedJordanRCFBlockDriverBridge K) A

end MatDecompFormal.Instances
