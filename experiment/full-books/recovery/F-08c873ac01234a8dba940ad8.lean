import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_08c873ac01234a8dba940ad8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name










-- Declarations for this item will be appended below by the statement pipeline.

open Matrix

section

variable {m n : ℕ}

/-  The transpose image of the nonnegative orthant in `ℝᵐ`, realized as the image of the positive
cone under `Aᵀ.mulVecLin`. -/

noncomputable abbrev recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) :
    PointedCone ℝ (Fin n → ℝ) :=
  (PointedCone.positive ℝ (Fin m → ℝ)).map Aᵀ.mulVecLin


example : @recovered_0 = @_root_.transpose_nonnegative_cone := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    c ∈ transpose_nonnegative_cone A ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  first
  | exact _root_.mem_transpose_nonnegative_cone
  | solve | apply _root_.mem_transpose_nonnegative_cone <;> assumption

#print axioms recovered_1

private noncomputable abbrev recovered_2 (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ

/- The vectors `x` satisfying `A *ᵥ x ≤ 0` are exactly the dual cone of the negative transpose
image of the nonnegative orthant. -/

example : @recovered_2 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.dotProductPairing") := rfl
#print axioms recovered_2
noncomputable abbrev dotProductPairing := @recovered_2

private theorem recovered_3
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ PointedCone.dual (dotProductPairing n)
        ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
            PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) ↔
      A *ᵥ x ≤ (0 : Fin m → ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.mem_dual_negativeTransposeImage_iff")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.mem_dual_negativeTransposeImage_iff") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    -c ∈ (PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.neg_mem_negativeTransposeImage_iff")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.neg_mem_negativeTransposeImage_iff") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ((((PointedCone.positive ℝ (Fin m → ℝ)).map f : PointedCone ℝ (Fin n → ℝ)) :
      Set (Fin n → ℝ))) =
      f '' Set.Ici (0 : Fin m → ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.positiveMap_eq_imageIci")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.positiveMap_eq_imageIci") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {z : Fin n → ℝ}
    (hz : z ∈ f '' Set.Ici (0 : Fin m → ℝ)) :
    ∃ y ∈ Set.Ici (0 : Fin m → ℝ), f y = z ∧
      ∀ y' ∈ Set.Ici (0 : Fin m → ℝ), f y' = z → ‖y‖ ≤ ‖y'‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsMinNormNonnegativePreimage")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsMinNormNonnegativePreimage") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin m → ℝ) :
    f x = Finset.univ.sum (fun i ↦ x i • f (fun j ↦ if i = j then 1 else 0)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.linearMap_apply_eq_sum_single")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.linearMap_apply_eq_sum_single") <;> assumption

#print axioms recovered_7

private noncomputable def recovered_8
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) :
    (s → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun a := ∑ i : s, a i • v i
  map_add' a b := by
    -- Sum coefficientwise to expose linearity on the finite support.
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
    -- Pull the scalar through the finite sum.
    simp [smul_smul, Finset.smul_sum]

/-  Helper for Lemma 2.5: the set of conical combinations supported on `s`. -/

example : @recovered_8 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.coneSliceLinMap") := rfl
#print axioms recovered_8
noncomputable abbrev coneSliceLinMap := @recovered_8

private noncomputable def recovered_9
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) : Set (Fin n → ℝ) :=
  coneSliceLinMap v s '' Set.Ici (0 : s → ℝ)

/-  Helper for Lemma 2.5: a simplicial cone slice is closed because its coefficient map is an
injective finite-dimensional linear embedding. -/

example : @recovered_9 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.coneSlice") := rfl
#print axioms recovered_9
noncomputable abbrev coneSlice := @recovered_9

private theorem recovered_10
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m))
    (hs_lin : LinearIndepOn ℝ v (s : Set (Fin m))) :
    IsClosed (coneSlice v s) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.coneSlice_isClosed")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.coneSlice_isClosed") <;> assumption

#print axioms recovered_10

private theorem recovered_11
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m))
    (hs_dep : ¬ LinearIndepOn ℝ v (s : Set (Fin m))) :
    ∃ d : Fin m → ℝ, s.sum (fun i ↦ d i • v i) = 0 ∧ ∃ i ∈ s, 0 < d i := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsDependenceWithPositiveCoefficient")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsDependenceWithPositiveCoefficient") <;> assumption

#print axioms recovered_11

private theorem recovered_12
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) (a : Fin m → ℝ)
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) :
    (s.filter (fun i ↦ 0 < a i)).sum (fun i ↦ a i • v i) = s.sum (fun i ↦ a i • v i) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.sum_filter_pos_eq")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.sum_filter_pos_eq") <;> assumption

#print axioms recovered_12

private theorem recovered_13
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (y : Fin m → ℝ)
    (hy : y ∈ Set.Ici (0 : Fin m → ℝ)) :
    f y =
      (Finset.univ.filter (fun i ↦ 0 < y i)).sum
        (fun i ↦ y i • f (fun j ↦ if i = j then 1 else 0)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.linearMap_apply_eq_sum_positiveSupport")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.linearMap_apply_eq_sum_positiveSupport") <;> assumption

#print axioms recovered_13

private theorem recovered_14
    {u : Fin m → ℝ} {v : ℕ → Fin m → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hu : u ∈ Set.Ici (0 : Fin m → ℝ))
    (hv_nonneg : ∀ k, v k ∈ Set.Ici (0 : Fin m → ℝ)) :
    ∀ᶠ k in Filter.atTop, v k - (1 / 2 : ℝ) • u ∈ Set.Ici (0 : Fin m → ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.eventually_sub_half_limit_mem_Ici")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.eventually_sub_half_limit_mem_Ici") <;> assumption

#print axioms recovered_14

private theorem recovered_15
    {ySeq : ℕ → Fin m → ℝ}
    (hy_unbounded : ¬ Bornology.IsBounded (Set.range ySeq)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖ySeq (φ k)‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsLargeNormSubsequence_of_not_bounded")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsLargeNormSubsequence_of_not_bounded") <;> assumption

#print axioms recovered_15

private theorem recovered_16
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hφ_large : ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖ySeq (φ k)‖) :
    ∃ u : Fin m → ℝ, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Filter.Tendsto (fun k ↦ ‖ySeq (φ (ψ k))‖⁻¹ • ySeq (φ (ψ k))) Filter.atTop (nhds u) ∧
      u ∈ Set.Ici (0 : Fin m → ℝ) ∧ f u = 0 ∧ ‖u‖ = 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsNormalizedKernelLimit_of_largeNormSubsequence")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.existsNormalizedKernelLimit_of_largeNormSubsequence") <;> assumption

#print axioms recovered_16

private theorem recovered_17
    {u : Fin m → ℝ} {v : ℕ → Fin m → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hu_norm : ‖u‖ = 1) :
    ∀ᶠ k in Filter.atTop, ‖v k - (1 / 2 : ℝ) • u‖ < 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.eventually_norm_sub_half_lt_one")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.eventually_norm_sub_half_lt_one") <;> assumption

#print axioms recovered_17

private theorem recovered_18
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (hySeq_bounded : Bornology.IsBounded (Set.range ySeq)) :
    ∃ y ∈ Set.Ici (0 : Fin m → ℝ), f y = z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.boundedNonnegativePreimages_hasLimitPreimage")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.boundedNonnegativePreimages_hasLimitPreimage") <;> assumption

#print axioms recovered_18

private theorem recovered_19
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (hySeq_min :
      ∀ k, ∀ y' ∈ Set.Ici (0 : Fin m → ℝ), f y' = zSeq k → ‖ySeq k‖ ≤ ‖y'‖) :
    Bornology.IsBounded (Set.range ySeq) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.minimalNormPreimageSequenceBounded")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.minimalNormPreimageSequenceBounded") <;> assumption

#print axioms recovered_19

private theorem recovered_20
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    closure (f '' Set.Ici (0 : Fin m → ℝ)) ⊆ f '' Set.Ici (0 : Fin m → ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.closure_imageIci_subset_imageIci")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.closure_imageIci_subset_imageIci") <;> assumption

#print axioms recovered_20

private theorem recovered_21
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
      PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.negativeTransposeImage_isClosed")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5.0.negativeTransposeImage_isClosed") <;> assumption

#print axioms recovered_21

theorem recovered_22
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  first
  | exact _root_.farkas_lemma_second_formulation
  | solve | apply _root_.farkas_lemma_second_formulation <;> assumption

#print axioms recovered_22

theorem recovered_23
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      c ∈ transpose_nonnegative_cone A := by
  first
  | exact _root_.farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone
  | solve | apply _root_.farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone <;> assumption

#print axioms recovered_23
end



end Recovery_F_08c873ac01234a8dba940ad8
