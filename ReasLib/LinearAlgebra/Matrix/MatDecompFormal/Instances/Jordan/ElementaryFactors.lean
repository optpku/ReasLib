/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.Jordan.GeneralizedCompanion
import ReasLib.LinearAlgebra.Matrix.MatDecompFormal.Instances.RationalCanonical.Details

/-!
# Elementary-Factor Companion Form

A matrix in elementary-factor companion form is a block diagonal of companion
matrices of positive powers of monic irreducible polynomials, up to reindexing.
This form gives generalized Jordan form, and a uniform conversion from rational
canonical form extends the result to matrices similar to a rational canonical matrix.
-/

universe u

namespace MatDecompFormal.Instances

open Matrix
open scoped Polynomial

/--
Data reindexing a matrix to a block diagonal of companion matrices of
`pᵢ ^ kᵢ`, with each `pᵢ` monic and irreducible and each `kᵢ` positive.
-/
structure ElementaryFactorData
    (K : Type u) [Field K] {ι : Type u}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) where
  factorIdx : Type u
  fintype_factorIdx : Fintype factorIdx
  decEq_factorIdx : DecidableEq factorIdx
  linearOrder_factorIdx : LinearOrder factorIdx
  poly : factorIdx → K[X]
  poly_monic : ∀ i, (poly i).Monic
  poly_irreducible : ∀ i, Irreducible (poly i)
  exponent : factorIdx → Nat
  exponent_pos : ∀ i, 0 < exponent i
  blockIndex :
    ι ≃ (i : factorIdx) × Fin ((poly i ^ exponent i).natDegree)
  block_form :
    Matrix.reindex blockIndex blockIndex A =
      @Matrix.blockDiagonal' factorIdx _ _ K decEq_factorIdx _ fun i =>
        companionMatrixFin (poly i ^ exponent i)

/-- The block diagonal of the companion matrices on the witness's dependent coordinates. -/
noncomputable def ElementaryFactorData.blockMatrix
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K} (data : ElementaryFactorData K A) :
    Matrix ((i : data.factorIdx) × Fin ((data.poly i ^ data.exponent i).natDegree))
      ((i : data.factorIdx) × Fin ((data.poly i ^ data.exponent i).natDegree)) K :=
  @Matrix.blockDiagonal' data.factorIdx _ _ K data.decEq_factorIdx _ fun i =>
    companionMatrixFin (data.poly i ^ data.exponent i)

/-- The matrix can be reindexed to companion blocks of positive powers of monic
irreducible polynomials. -/
def HasElementaryFactorCompanionForm
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (A : Matrix ι ι K) : Prop :=
  Nonempty (ElementaryFactorData K A)

private theorem hasGeneralizedJordanMatrix_of_companionBlocks
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {α : Type u} [Fintype α] [DecidableEq α] [LinearOrder α]
    {n : α → Nat} {A : Matrix ι ι K}
    (blocks : ∀ i, Matrix (Fin (n i)) (Fin (n i)) K)
    (e : ι ≃ (i : α) × Fin (n i))
    (hEq : Matrix.reindex e e A = Matrix.blockDiagonal' blocks)
    (hblocks : ∀ i, HasGeneralizedJordanMatrix (blocks i)) :
    HasGeneralizedJordanMatrix A := by
  let coordFintype := Sigma.instFintype (ι := α) (κ := fun i => Fin (n i))
  let coordDecEq := Sigma.instDecidableEqSigma (α := α) (β := fun i => Fin (n i))
  let coordEquiv := @Fintype.equivFin ((i : α) × Fin (n i)) coordFintype
  let coordOrder := LinearOrder.lift' coordEquiv coordEquiv.injective
  have hBlockDiagonal :=
    @hasGeneralizedJordanMatrix_blockDiagonal' (K := K) (α := α) (β := fun i => Fin (n i))
      _ _ _ _ _ _ _ coordOrder blocks hblocks
  rw [← hEq] at hBlockDiagonal
  have hBack :=
    @hasGeneralizedJordanMatrix_reindex (K := K) (ι := (i : α) × Fin (n i)) (κ := ι)
      _ coordFintype coordDecEq coordOrder _ _ _ e.symm _ hBlockDiagonal
  simpa [Matrix.reindex_apply] using hBack

/-- A matrix presented by elementary-factor companion blocks has generalized Jordan form. -/
theorem hasGeneralizedJordanMatrix_of_elementaryFactorData
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K}
    (data : ElementaryFactorData K A) :
    HasGeneralizedJordanMatrix A := by
  refine @hasGeneralizedJordanMatrix_of_companionBlocks K ι _ _ _ _
    data.factorIdx data.fintype_factorIdx data.decEq_factorIdx data.linearOrder_factorIdx
    _ A (fun i => companionMatrixFin (data.poly i ^ data.exponent i))
    data.blockIndex data.block_form ?_
  intro i
  exact companionMatrixFin_power_hasGeneralizedJordan
    (data.poly_monic i) (data.poly_irreducible i) (data.exponent_pos i)

/--
Elementary-factor companion data gives generalized Jordan form when every
block has exponent one.
-/
theorem hasGeneralizedJordanMatrix_of_elementaryFactorData_exponent_one
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K}
    (data : ElementaryFactorData K A)
    (hexp : ∀ i, data.exponent i = 1) :
    HasGeneralizedJordanMatrix A := by
  refine @hasGeneralizedJordanMatrix_of_companionBlocks K ι _ _ _ _
    data.factorIdx data.fintype_factorIdx data.decEq_factorIdx data.linearOrder_factorIdx
    _ A (fun i => companionMatrixFin (data.poly i ^ data.exponent i))
    data.blockIndex data.block_form ?_
  intro i
  have hpow_monic : (data.poly i ^ data.exponent i).Monic :=
    (data.poly_monic i).pow (data.exponent i)
  have hnatDegree_pos : 0 < (data.poly i ^ data.exponent i).natDegree := by
    rw [(data.poly_monic i).natDegree_pow]
    exact Nat.mul_pos (data.exponent_pos i) (data.poly_irreducible i).natDegree_pos
  have hcomp :
      SingleCompanionBlockForm
        (companionMatrixFin (data.poly i ^ data.exponent i))
        (data.poly i ^ (1 : Nat)) := by
    simpa [hexp i] using
      (singleCompanionBlockForm_companionMatrixFin
        (data.poly i ^ data.exponent i) hpow_monic hnatDegree_pos)
  exact companion_power_one_hasGeneralizedJordan
    (K := K) (ι := Fin ((data.poly i ^ data.exponent i).natDegree))
    (data.poly_monic i) (data.poly_irreducible i) hcomp

/-- Elementary-factor companion form gives generalized Jordan form. -/
theorem hasGeneralizedJordanMatrix_of_elementaryFactorCompanionForm
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {A : Matrix ι ι K}
    (hA : HasElementaryFactorCompanionForm A) :
    HasGeneralizedJordanMatrix A := by
  rcases hA with ⟨data⟩
  exact hasGeneralizedJordanMatrix_of_elementaryFactorData data

/--
A uniform implication from rational canonical form to elementary-factor
companion form for finite ordered matrix indices over `K`.
-/
structure RationalCanonicalToElementaryBridge
    (K : Type u) [Field K] : Type (u + 1) where
  elementary_form_of_rational_canonical :
    ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      {A : Matrix ι ι K},
      IsRationalCanonicalMatrix A →
        HasElementaryFactorCompanionForm A

/-- A family of concrete elementary-factor presentations for rational canonical
matrices supplies the uniform implication that such presentations exist. -/
def RationalCanonicalToElementaryBridge.ofData
    {K : Type u} [Field K]
    (toData : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
      {A : Matrix ι ι K}, IsRationalCanonicalMatrix A → ElementaryFactorData K A) :
    RationalCanonicalToElementaryBridge K where
  elementary_form_of_rational_canonical hA := ⟨toData hA⟩

/--
A matrix similar to a rational canonical matrix has generalized Jordan form
if every rational canonical matrix over the field has elementary-factor
companion form.
-/
theorem hasGeneralizedJordanMatrix_of_hasRationalCanonical_elementary_bridge
    {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (elementaryBridge : RationalCanonicalToElementaryBridge K)
    {A : Matrix ι ι K}
    (hA : HasRationalCanonical A) :
    HasGeneralizedJordanMatrix A := by
  rcases hA with ⟨P, Pinv, C, hInv, hC, hEq⟩
  have hElementaryC : HasElementaryFactorCompanionForm C :=
    elementaryBridge.elementary_form_of_rational_canonical hC
  have hGeneralizedC : HasGeneralizedJordanMatrix C :=
    hasGeneralizedJordanMatrix_of_elementaryFactorCompanionForm hElementaryC
  rcases hGeneralizedC with ⟨S, J, hS, hJ, hCJ⟩
  refine ⟨P * S, J, ?_, hJ, ?_⟩
  · exact (invertibleMatrix_of_hasMatrixInverse hInv).mul hS
  · have hPinv_eq : P⁻¹ = Pinv := Matrix.inv_eq_right_inv hInv.2
    calc
      A = P * C * Pinv := hEq
      _ = P * (S * J * S⁻¹) * Pinv := by
        rw [hCJ]
      _ = P * (S * J * S⁻¹) * P⁻¹ := by
        rw [hPinv_eq]
      _ = (P * S) * J * (P * S)⁻¹ := by
        rw [Matrix.mul_inv_rev]
        simp [Matrix.mul_assoc]
end MatDecompFormal.Instances
