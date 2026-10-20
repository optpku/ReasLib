import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_5
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReasLib.Analysis.Convex.Farkas
import ReasLib.Analysis.Convex.OrthantImage
import ReasLib.Analysis.Normed.Subsequence
import ReasLib.LinearAlgebra.LinearIndependent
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










                                                                               

open Matrix

section

variable {m n : ℕ}

                                                                                                 
                             

noncomputable abbrev recovered_0 (A : Matrix (Fin m) (Fin n) ℝ) :
    PointedCone ℝ (Fin n → ℝ) :=
  (PointedCone.positive ℝ (Fin m → ℝ)).map Aᵀ.mulVecLin


example : @recovered_0 = (by first | exact @_root_.transpose_nonnegative_cone | (apply _root_.transpose_nonnegative_cone <;> assumption) | (intros; apply _root_.transpose_nonnegative_cone <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev transpose_nonnegative_cone (A : Matrix (Fin m) (Fin n) ℝ) :
    PointedCone ℝ (Fin n → ℝ) :=
  (PointedCone.positive ℝ (Fin m → ℝ)).map Aᵀ.mulVecLin


@[simp] theorem recovered_1
    (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) :
    c ∈ transpose_nonnegative_cone A ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  first
  | exact _root_.mem_transpose_nonnegative_cone
  | exact _root_.mem_transpose_nonnegative_cone (A := A) (c := c)
  | solve | apply _root_.mem_transpose_nonnegative_cone <;> assumption
  | solve | symm; apply _root_.mem_transpose_nonnegative_cone <;> assumption

#print axioms recovered_1
alias «mem_transpose_nonnegative_cone» := recovered_1

private noncomputable abbrev recovered_2 (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ

                                                                                              
                                    

theorem recovered_owner_equation_2 (n : ℕ) : recovered_2 (n := n) = (_root_.dotProductBilin ℝ ℝ) := by rfl
#print axioms recovered_owner_equation_2
#print axioms recovered_2
private noncomputable abbrev dotProductPairing (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ

                                                                                              
                                    

private theorem recovered_3
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ∈ PointedCone.dual (dotProductPairing n)
        ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
            PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) ↔
      A *ᵥ x ≤ (0 : Fin m → ℝ) := by
  first
  | exact _root_.Matrix.mem_dual_negativeTransposeImage_iff
  | exact _root_.Matrix.mem_dual_negativeTransposeImage_iff (A := A) (x := x)
  | solve | apply _root_.Matrix.mem_dual_negativeTransposeImage_iff <;> assumption
  | solve | symm; apply _root_.Matrix.mem_dual_negativeTransposeImage_iff <;> assumption

#print axioms recovered_3
alias «mem_dual_negativeTransposeImage_iff» := recovered_3

private theorem recovered_4
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    -c ∈ (PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  first
  | exact _root_.Matrix.neg_mem_negativeTransposeImage_iff
  | exact _root_.Matrix.neg_mem_negativeTransposeImage_iff (c := c) (A := A)
  | solve | apply _root_.Matrix.neg_mem_negativeTransposeImage_iff <;> assumption
  | solve | symm; apply _root_.Matrix.neg_mem_negativeTransposeImage_iff <;> assumption

#print axioms recovered_4
alias «neg_mem_negativeTransposeImage_iff» := recovered_4

private theorem recovered_5
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ((((PointedCone.positive ℝ (Fin m → ℝ)).map f : PointedCone ℝ (Fin n → ℝ)) :
      Set (Fin n → ℝ))) =
      f '' Set.Ici (0 : Fin m → ℝ) := by
  first
  | exact _root_.PointedCone.coe_map
  | exact _root_.PointedCone.coe_map (f := f)
  | solve | apply _root_.PointedCone.coe_map <;> assumption
  | solve | symm; apply _root_.PointedCone.coe_map <;> assumption

#print axioms recovered_5
alias «positiveMap_eq_imageIci» := recovered_5

private theorem recovered_6
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) {z : Fin n → ℝ}
    (hz : z ∈ f '' Set.Ici (0 : Fin m → ℝ)) :
    ∃ y ∈ Set.Ici (0 : Fin m → ℝ), f y = z ∧
      ∀ y' ∈ Set.Ici (0 : Fin m → ℝ), f y' = z → ‖y‖ ≤ ‖y'‖ := by
  first
  | exact _root_.NonnegativeOrthant.exists_minNorm_preimage
  | exact _root_.NonnegativeOrthant.exists_minNorm_preimage (f := f) (z := z) (hz := hz)
  | solve | apply _root_.NonnegativeOrthant.exists_minNorm_preimage <;> assumption
  | solve | symm; apply _root_.NonnegativeOrthant.exists_minNorm_preimage <;> assumption

#print axioms recovered_6
alias «existsMinNormNonnegativePreimage» := recovered_6

private theorem recovered_7
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (x : Fin m → ℝ) :
    f x = Finset.univ.sum (fun i ↦ x i • f (fun j ↦ if i = j then 1 else 0)) := by
  first
  | exact _root_.LinearMap.pi_apply_eq_sum_univ
  | exact _root_.LinearMap.pi_apply_eq_sum_univ (f := f) (x := x)
  | solve | apply _root_.LinearMap.pi_apply_eq_sum_univ <;> assumption
  | solve | symm; apply _root_.LinearMap.pi_apply_eq_sum_univ <;> assumption

#print axioms recovered_7
alias «linearMap_apply_eq_sum_single» := recovered_7

private noncomputable def recovered_8
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) :
    (s → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun a := ∑ i : s, a i • v i
  map_add' a b := by
                                                                     
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
                                              
    simp [smul_smul, Finset.smul_sum]

                                                                              

theorem recovered_owner_equation_8 (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) : recovered_8 (v := v) (s := s) = (_root_.Fintype.linearCombination ℝ (fun i : s => v i)) := by rfl
#print axioms recovered_owner_equation_8
#print axioms recovered_8
private noncomputable abbrev coneSliceLinMap
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) :
    (s → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun a := ∑ i : s, a i • v i
  map_add' a b := by
                                                                     
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' r a := by
                                              
    simp [smul_smul, Finset.smul_sum]

                                                                              

private noncomputable def recovered_9
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) : Set (Fin n → ℝ) :=
  coneSliceLinMap v s '' Set.Ici (0 : s → ℝ)

                                                                                             
                                                 

theorem recovered_owner_equation_9 (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) : recovered_9 (v := v) (s := s) = (_root_.Set.image (coneSliceLinMap v s) (Set.Ici (0 : s → ℝ))) := by rfl
#print axioms recovered_owner_equation_9
#print axioms recovered_9
private noncomputable abbrev coneSlice
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) : Set (Fin n → ℝ) :=
  coneSliceLinMap v s '' Set.Ici (0 : s → ℝ)

                                                                                             
                                                 

private theorem recovered_10
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m))
    (hs_lin : LinearIndepOn ℝ v (s : Set (Fin m))) :
    IsClosed (coneSlice v s) := by
  let L := coneSliceLinMap v s
  have hLin : LinearIndependent ℝ (fun i : s ↦ v i) := by
    simpa [LinearIndepOn] using hs_lin
  have hker : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a hzero
    rw [Fintype.linearIndependent_iff] at hLin
    ext i
    exact hLin a (by simpa [coneSliceLinMap, L] using hzero) i
  have hClosedEmbedding : Topology.IsClosedEmbedding L :=
    LinearMap.isClosedEmbedding_of_injective hker
  -- Push closedness of the orthant through the closed embedding.
  simpa [coneSlice, L] using hClosedEmbedding.isClosedMap _ isClosed_Ici

/-  Helper for Lemma 2.5: a dependent finite family admits a vanishing relation with at least one
strictly positive coefficient after a possible global sign flip. -/

#print axioms recovered_10
alias «coneSlice_isClosed» := recovered_10

private theorem recovered_11
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m))
    (hs_dep : ¬ LinearIndepOn ℝ v (s : Set (Fin m))) :
    ∃ d : Fin m → ℝ, s.sum (fun i ↦ d i • v i) = 0 ∧ ∃ i ∈ s, 0 < d i := by
  first
  | exact _root_.exists_sum_smul_eq_zero_pos_of_not_linearIndepOn
  | exact _root_.exists_sum_smul_eq_zero_pos_of_not_linearIndepOn (v := v) (s := s) (hs_dep := hs_dep)
  | solve | apply _root_.exists_sum_smul_eq_zero_pos_of_not_linearIndepOn <;> assumption
  | solve | symm; apply _root_.exists_sum_smul_eq_zero_pos_of_not_linearIndepOn <;> assumption

#print axioms recovered_11
alias «existsDependenceWithPositiveCoefficient» := recovered_11

private theorem recovered_12
    (v : Fin m → Fin n → ℝ) (s : Finset (Fin m)) (a : Fin m → ℝ)
    (ha_nonneg : ∀ i ∈ s, 0 ≤ a i) :
    (s.filter (fun i ↦ 0 < a i)).sum (fun i ↦ a i • v i) = s.sum (fun i ↦ a i • v i) := by
  -- Terms outside the positive support vanish because nonnegativity forces them to be zero.
  symm
  rw [Finset.sum_filter_of_ne]
  intro i hi hi_term
  have hai_ne : a i ≠ 0 := by
    intro hai
    apply hi_term
    simp [hai]
  exact lt_of_le_of_ne (ha_nonneg i hi) (by simpa [eq_comm] using hai_ne)

/-  Helper for Lemma 2.5: applying a linear map to a nonnegative vector expands as a conical sum
over its actual positive support. -/

#print axioms recovered_12
alias «sum_filter_pos_eq» := recovered_12

private theorem recovered_13
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (y : Fin m → ℝ)
    (hy : y ∈ Set.Ici (0 : Fin m → ℝ)) :
    f y =
      (Finset.univ.filter (fun i ↦ 0 < y i)).sum
        (fun i ↦ y i • f (fun j ↦ if i = j then 1 else 0)) := by
  first
  | exact _root_.NonnegativeOrthant.linearMap_apply_eq_sum_positiveSupport
  | exact _root_.NonnegativeOrthant.linearMap_apply_eq_sum_positiveSupport (f := f) (y := y) (hy := hy)
  | solve | apply _root_.NonnegativeOrthant.linearMap_apply_eq_sum_positiveSupport <;> assumption
  | solve | symm; apply _root_.NonnegativeOrthant.linearMap_apply_eq_sum_positiveSupport <;> assumption

#print axioms recovered_13
alias «linearMap_apply_eq_sum_positiveSupport» := recovered_13

private theorem recovered_14
    {u : Fin m → ℝ} {v : ℕ → Fin m → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hu : u ∈ Set.Ici (0 : Fin m → ℝ))
    (hv_nonneg : ∀ k, v k ∈ Set.Ici (0 : Fin m → ℝ)) :
    ∀ᶠ k in Filter.atTop, v k - (1 / 2 : ℝ) • u ∈ Set.Ici (0 : Fin m → ℝ) := by
  first
  | exact _root_.NonnegativeOrthant.eventually_sub_half_limit_mem_Ici
  | exact _root_.NonnegativeOrthant.eventually_sub_half_limit_mem_Ici (u := u) (v := v) (hv := hv) (hu := hu) (hv_nonneg := hv_nonneg)
  | solve | apply _root_.NonnegativeOrthant.eventually_sub_half_limit_mem_Ici <;> assumption
  | solve | symm; apply _root_.NonnegativeOrthant.eventually_sub_half_limit_mem_Ici <;> assumption

#print axioms recovered_14
alias «eventually_sub_half_limit_mem_Ici» := recovered_14

private theorem recovered_15
    {ySeq : ℕ → Fin m → ℝ}
    (hy_unbounded : ¬ Bornology.IsBounded (Set.range ySeq)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ ‖ySeq (φ k)‖ := by
  first
  | exact _root_.exists_strictMono_norm_ge_of_unbounded
  | exact _root_.exists_strictMono_norm_ge_of_unbounded (ySeq := ySeq) (hy_unbounded := hy_unbounded)
  | solve | apply _root_.exists_strictMono_norm_ge_of_unbounded <;> assumption
  | solve | symm; apply _root_.exists_strictMono_norm_ge_of_unbounded <;> assumption

#print axioms recovered_15
alias «existsLargeNormSubsequence_of_not_bounded» := recovered_15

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
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.existsNormalizedKernelLimit_of_largeNormSubsequence")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.existsNormalizedKernelLimit_of_largeNormSubsequence") (f := f) (z := z) (zSeq := zSeq) (ySeq := ySeq) (hzSeq := hzSeq) (hySeq_nonneg := hySeq_nonneg) (hySeq_map := hySeq_map) (φ := φ) (hφ := hφ) (hφ_large := hφ_large)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.existsNormalizedKernelLimit_of_largeNormSubsequence") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.existsNormalizedKernelLimit_of_largeNormSubsequence") <;> assumption

#print axioms recovered_16
alias «existsNormalizedKernelLimit_of_largeNormSubsequence» := recovered_16

private theorem recovered_17
    {u : Fin m → ℝ} {v : ℕ → Fin m → ℝ}
    (hv : Filter.Tendsto v Filter.atTop (nhds u))
    (hu_norm : ‖u‖ = 1) :
    ∀ᶠ k in Filter.atTop, ‖v k - (1 / 2 : ℝ) • u‖ < 1 := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.eventually_norm_sub_half_lt_one")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.eventually_norm_sub_half_lt_one") (u := u) (v := v) (hv := hv) (hu_norm := hu_norm)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.eventually_norm_sub_half_lt_one") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.OrthantImage.0.NonnegativeOrthant.eventually_norm_sub_half_lt_one") <;> assumption

#print axioms recovered_17
alias «eventually_norm_sub_half_lt_one» := recovered_17

private theorem recovered_18
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    {z : Fin n → ℝ} {zSeq : ℕ → Fin n → ℝ} {ySeq : ℕ → Fin m → ℝ}
    (hzSeq : Filter.Tendsto zSeq Filter.atTop (nhds z))
    (hySeq_nonneg : ∀ k, ySeq k ∈ Set.Ici (0 : Fin m → ℝ))
    (hySeq_map : ∀ k, f (ySeq k) = zSeq k)
    (hySeq_bounded : Bornology.IsBounded (Set.range ySeq)) :
    ∃ y ∈ Set.Ici (0 : Fin m → ℝ), f y = z := by
  first
  | exact _root_.NonnegativeOrthant.boundedPreimages_hasLimitPreimage
  | exact _root_.NonnegativeOrthant.boundedPreimages_hasLimitPreimage (f := f) (z := z) (zSeq := zSeq) (ySeq := ySeq) (hzSeq := hzSeq) (hySeq_nonneg := hySeq_nonneg) (hySeq_map := hySeq_map) (hySeq_bounded := hySeq_bounded)
  | solve | apply _root_.NonnegativeOrthant.boundedPreimages_hasLimitPreimage <;> assumption
  | solve | symm; apply _root_.NonnegativeOrthant.boundedPreimages_hasLimitPreimage <;> assumption

#print axioms recovered_18
alias «boundedNonnegativePreimages_hasLimitPreimage» := recovered_18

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
  | exact _root_.NonnegativeOrthant.minimalNormPreimageSequenceBounded
  | exact _root_.NonnegativeOrthant.minimalNormPreimageSequenceBounded (f := f) (z := z) (zSeq := zSeq) (ySeq := ySeq) (hzSeq := hzSeq) (hySeq_nonneg := hySeq_nonneg) (hySeq_map := hySeq_map) (hySeq_min := hySeq_min)
  | solve | apply _root_.NonnegativeOrthant.minimalNormPreimageSequenceBounded <;> assumption
  | solve | symm; apply _root_.NonnegativeOrthant.minimalNormPreimageSequenceBounded <;> assumption

#print axioms recovered_19
alias «minimalNormPreimageSequenceBounded» := recovered_19

private theorem recovered_20
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    closure (f '' Set.Ici (0 : Fin m → ℝ)) ⊆ f '' Set.Ici (0 : Fin m → ℝ) := by
  intro z hz
  simpa only [(NonnegativeOrthant.isClosed_image f).closure_eq] using hz

#print axioms recovered_20
alias «closure_imageIci_subset_imageIci» := recovered_20

private theorem recovered_21
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsClosed ((((PointedCone.positive ℝ (Fin m → ℝ)).map (-Aᵀ).mulVecLin :
      PointedCone ℝ (Fin n → ℝ)) : Set (Fin n → ℝ))) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Farkas.0.Matrix.negativeTransposeImage_isClosed")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Farkas.0.Matrix.negativeTransposeImage_isClosed") (A := A)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Farkas.0.Matrix.negativeTransposeImage_isClosed") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Farkas.0.Matrix.negativeTransposeImage_isClosed") <;> assumption

#print axioms recovered_21
alias «negativeTransposeImage_isClosed» := recovered_21

theorem recovered_22
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      ∃ y ∈ Set.Ici (0 : Fin m → ℝ), Aᵀ *ᵥ y = c := by
  first
  | exact _root_.farkas_lemma_second_formulation
  | exact _root_.farkas_lemma_second_formulation (c := c) (A := A)
  | solve | apply _root_.farkas_lemma_second_formulation <;> assumption
  | solve | symm; apply _root_.farkas_lemma_second_formulation <;> assumption

#print axioms recovered_22
alias «farkas_lemma_second_formulation» := recovered_22

theorem recovered_23
    (c : Fin n → ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (∀ x : Fin n → ℝ, A *ᵥ x ≤ (0 : Fin m → ℝ) → dotProduct c x ≤ 0) ↔
      c ∈ transpose_nonnegative_cone A := by
  first
  | exact _root_.farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone
  | exact _root_.farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone (c := c) (A := A)
  | solve | apply _root_.farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone <;> assumption
  | solve | symm; apply _root_.farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone <;> assumption

#print axioms recovered_23
alias «farkas_lemma_second_formulation_iff_mem_transpose_nonnegative_cone» := recovered_23
end



end Recovery_F_08c873ac01234a8dba940ad8
