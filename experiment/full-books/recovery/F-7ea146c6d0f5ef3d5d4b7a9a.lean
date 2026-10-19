import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7ea146c6d0f5ef3d5d4b7a9a

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name









                                                                               

open WithLp (toLp)
open scoped BigOperators

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "F" =>
  (PiLp.separableSum (fun _ : ι ↦ negative_log_barrier) : E → EReal)

                                                                                                

private theorem recovered_0 (x : E) :
    F x =
      if ∀ i, 0 < x i then ((-∑ i, Real.log (x i) : ℝ) : EReal) else ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.piLp_sum_negative_log_barrier_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.piLp_sum_negative_log_barrier_apply") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.piLp_sum_negative_log_barrier_apply") <;> assumption

#print axioms recovered_0

def recovered_1 (α : ℝ) : Set E :=
  {x | (∀ i, 0 < x i) ∧ α ≤ ∏ i, x i}

                                                                                                
                                                       
@[simp]

example : @recovered_1 = @_root_.positiveProductSuperlevelSet := rfl
#print axioms recovered_1

theorem recovered_2 (α : ℝ) (x : E) :
    x ∈ positiveProductSuperlevelSet α ↔
      (∀ i, 0 < x i) ∧ α ≤ ∏ i, x i := by
  first
  | exact _root_.mem_positiveProductSuperlevelSet_iff
  | exact _root_.mem_positiveProductSuperlevelSet_iff (α := α) (x := x)
  | solve | apply _root_.mem_positiveProductSuperlevelSet_iff <;> assumption

#print axioms recovered_2

theorem recovered_3 (x : E) :
    x ∈ effective_domain F ↔ ∀ i, 0 < x i := by
  first
  | exact _root_.mem_effective_domain_separableSum_negative_log_barrier_iff
  | exact _root_.mem_effective_domain_separableSum_negative_log_barrier_iff (x := x)
  | solve | apply _root_.mem_effective_domain_separableSum_negative_log_barrier_iff <;> assumption

#print axioms recovered_3

theorem recovered_4 (x : E) (lam : PosReal) (j : ι) :
    0 < (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2 := by
  first
  | exact _root_.activePoint_coordinate_pos
  | exact _root_.activePoint_coordinate_pos (x := x) (lam := lam) (j := j)
  | solve | apply _root_.activePoint_coordinate_pos <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    IsProperExtendedRealFunction F ∧ LowerSemicontinuous F ∧ is_convex_function F := by
  first
  | exact _root_.separableSum_negative_log_barrier_proper_closed_convex
  | solve | apply _root_.separableSum_negative_log_barrier_proper_closed_convex <;> assumption

#print axioms recovered_5

lemma recovered_6 (z : E) (lam : PosReal) :
    ((lam : ℝ) * (-(∑ i, Real.log (z i))) : ℝ) =
      ∑ i, ((lam : ℝ) * (-Real.log (z i))) := by
  first
  | exact _root_.scaled_negative_log_barrier_sum_real
  | exact _root_.scaled_negative_log_barrier_sum_real (z := z) (lam := lam)
  | solve | apply _root_.scaled_negative_log_barrier_sum_real <;> assumption

#print axioms recovered_6

lemma recovered_7
    (z : E) (lam : PosReal) (hz : ∀ i, 0 < z i) :
    (((lam : EReal) • F) z) =
      PiLp.separableSum (fun _ : ι ↦ ((lam : EReal) • negative_log_barrier)) z := by
  first
  | exact _root_.scaled_separableSum_negative_log_barrier_apply_of_pos
  | exact _root_.scaled_separableSum_negative_log_barrier_apply_of_pos (z := z) (lam := lam) (hz := hz)
  | solve | apply _root_.scaled_separableSum_negative_log_barrier_apply_of_pos <;> assumption

#print axioms recovered_7

lemma recovered_8
    (z : E) (lam : PosReal) (hz : ¬ ∀ i, 0 < z i) :
    (((lam : EReal) • F) z) =
      PiLp.separableSum (fun _ : ι ↦ ((lam : EReal) • negative_log_barrier)) z := by
  first
  | exact _root_.scaled_separableSum_negative_log_barrier_apply_of_not_pos
  | exact _root_.scaled_separableSum_negative_log_barrier_apply_of_not_pos (z := z) (lam := lam) (hz := hz)
  | solve | apply _root_.scaled_separableSum_negative_log_barrier_apply_of_not_pos <;> assumption

#print axioms recovered_8

theorem recovered_9 (lam : PosReal) :
    ((lam : EReal) • F) =
      PiLp.separableSum (fun _ : ι ↦ ((lam : EReal) • negative_log_barrier)) := by
  first
  | exact _root_.smul_separableSum_negative_log_barrier_eq
  | exact _root_.smul_separableSum_negative_log_barrier_eq (lam := lam)
  | solve | apply _root_.smul_separableSum_negative_log_barrier_eq <;> assumption

#print axioms recovered_9

private lemma recovered_10 (lam : PosReal) :
    IsProperExtendedRealFunction ((lam : EReal) • negative_log_barrier) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.scaled_negative_log_barrier_proper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.scaled_negative_log_barrier_proper") (lam := lam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.scaled_negative_log_barrier_proper") <;> assumption

#print axioms recovered_10

private theorem recovered_11
    (lam : PosReal) (x : E) :
    prox[PiLp.separableSum (fun _ : ι ↦ (lam : EReal) • negative_log_barrier)] x =
      {toLp 2 fun j ↦ (x j + Real.sqrt (x j ^ 2 + 4 * (lam : ℝ))) / 2} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.prox_piLp_log_barrier_penalty_eq_singleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.prox_piLp_log_barrier_penalty_eq_singleton") (lam := lam) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_35.0.prox_piLp_log_barrier_penalty_eq_singleton") <;> assumption

#print axioms recovered_11

theorem recovered_12
    (α : PosReal) :
    positiveProductSuperlevelSet (α : ℝ) =
      F ⁻¹' Set.Iic (((-Real.log (α : ℝ) : ℝ)) : EReal) := by
  first
  | exact _root_.positiveProductSuperlevelSet_eq_sublevelSet
  | exact _root_.positiveProductSuperlevelSet_eq_sublevelSet (α := α)
  | solve | apply _root_.positiveProductSuperlevelSet_eq_sublevelSet <;> assumption

#print axioms recovered_12

theorem recovered_13
    (α : PosReal) (x : E) (lam : PosReal) :
    level_set_projection_residual F (-Real.log (α : ℝ)) x (lam : ℝ) =
      -(∑ j, Real.log ((x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2)) +
        Real.log (α : ℝ) := by
  first
  | exact _root_.positiveProductProjectionResidual_eq
  | exact _root_.positiveProductProjectionResidual_eq (α := α) (x := x) (lam := lam)
  | solve | apply _root_.positiveProductProjectionResidual_eq <;> assumption

#print axioms recovered_13

theorem recovered_14
    (α : PosReal) (x : E) :
    AntitoneOn (level_set_projection_residual F (-Real.log (α : ℝ)) x) (Set.Ici 0) := by
  first
  | exact _root_.positiveProductProjectionResidual_antitoneOn_nonneg
  | exact _root_.positiveProductProjectionResidual_antitoneOn_nonneg (α := α) (x := x)
  | solve | apply _root_.positiveProductProjectionResidual_antitoneOn_nonneg <;> assumption

#print axioms recovered_14

theorem recovered_15
    (α : ℝ) (x : E) (hx : x ∈ positiveProductSuperlevelSet α) :
    P[positiveProductSuperlevelSet α] x = {x} := by
  first
  | exact _root_.projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_mem
  | exact _root_.projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_mem (α := α) (x := x) (hx := hx)
  | solve | apply _root_.projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_mem <;> assumption

#print axioms recovered_15

theorem recovered_16
    (α : PosReal) (x : E)
    (lam : PosReal)
    (hroot :
      (α : ℝ) =
        ∏ j, (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2) :
    P[positiveProductSuperlevelSet (α : ℝ)] x =
      {toLp 2 fun j ↦ (x j + Real.sqrt (x j ^ (2 : ℕ) + 4 * (lam : ℝ))) / 2} := by
  first
  | exact _root_.projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_root
  | exact _root_.projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_root (α := α) (x := x) (lam := lam) (hroot := hroot)
  | solve | apply _root_.projection_mapping_positiveProductSuperlevelSet_eq_singleton_of_root <;> assumption

#print axioms recovered_16
end


end


end Recovery_F_7ea146c6d0f5ef3d5d4b7a9a
