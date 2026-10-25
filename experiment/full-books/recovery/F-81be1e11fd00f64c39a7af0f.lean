import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Lemma_6_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_8
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_2
import ReasLib.Analysis.Optimization.ScalarProximal
import ReasLib.Analysis.Real.Interval
import ReasLib.Analysis.Real.Sqrt
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_81be1e11fd00f64c39a7af0f








                                                                               

noncomputable section

                                                                                            
                                                                                           
                                                                                               
                                                                                        
                                                                                               
                                                                                               
                                                                     

                                                                                       

def recovered_0 (mu : ℝ) : ℝ → EReal :=
  extendedIndicator (Set.Ici (0 : ℝ)) + Real.toEReal ∘ fun x ↦ mu * x

                                                                                        

example : @recovered_0 = (by first | exact @_root_.nonnegative_linear_penalty | (apply _root_.nonnegative_linear_penalty <;> assumption) | (intros; apply _root_.nonnegative_linear_penalty <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (mu x : ℝ) :
    nonnegative_linear_penalty mu x =
      if 0 ≤ x then ((mu * x : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.nonnegative_linear_penalty_apply
  | exact _root_.nonnegative_linear_penalty_apply (mu := mu) (x := x)
  | solve | apply _root_.nonnegative_linear_penalty_apply <;> assumption
  | solve | symm; apply _root_.nonnegative_linear_penalty_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (mu : ℝ) :
    IsProperExtendedRealFunction (nonnegative_linear_penalty mu) := by
  first
  | exact _root_.isProper_nonnegative_linear_penalty
  | exact _root_.isProper_nonnegative_linear_penalty (mu := mu)
  | solve | apply _root_.isProper_nonnegative_linear_penalty <;> assumption
  | solve | symm; apply _root_.isProper_nonnegative_linear_penalty <;> assumption

#print axioms recovered_2

def recovered_3 (lam : ℝ) : ℝ → EReal :=
  Real.toEReal ∘ fun x ↦ lam * |x|

                                                                            

example : @recovered_3 = (by first | exact @_root_.absolute_value_penalty | (apply _root_.absolute_value_penalty <;> assumption) | (intros; apply _root_.absolute_value_penalty <;> assumption)) := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (lam x : ℝ) :
    absolute_value_penalty lam x = ((lam * |x| : ℝ) : EReal) := by
  first
  | exact _root_.absolute_value_penalty_apply
  | exact _root_.absolute_value_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.absolute_value_penalty_apply <;> assumption
  | solve | symm; apply _root_.absolute_value_penalty_apply <;> assumption

#print axioms recovered_4

def recovered_5 (lam : ℝ) : ℝ → EReal :=
  extendedIndicator (Set.Ici (0 : ℝ)) + Real.toEReal ∘ fun x ↦ lam * x ^ 3

                                                                                       

example : @recovered_5 = (by first | exact @_root_.nonnegative_cubic_penalty | (apply _root_.nonnegative_cubic_penalty <;> assumption) | (intros; apply _root_.nonnegative_cubic_penalty <;> assumption)) := rfl
#print axioms recovered_5

@[simp] theorem recovered_6 (lam x : ℝ) :
    nonnegative_cubic_penalty lam x =
      if 0 ≤ x then ((lam * x ^ 3 : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.nonnegative_cubic_penalty_apply
  | exact _root_.nonnegative_cubic_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.nonnegative_cubic_penalty_apply <;> assumption
  | solve | symm; apply _root_.nonnegative_cubic_penalty_apply <;> assumption

#print axioms recovered_6

theorem recovered_7 (lam : ℝ) :
    IsProperExtendedRealFunction (nonnegative_cubic_penalty lam) := by
  first
  | exact _root_.isProper_nonnegative_cubic_penalty
  | exact _root_.isProper_nonnegative_cubic_penalty (lam := lam)
  | solve | apply _root_.isProper_nonnegative_cubic_penalty <;> assumption
  | solve | symm; apply _root_.isProper_nonnegative_cubic_penalty <;> assumption

#print axioms recovered_7

theorem recovered_8
    (lam x : ℝ) (hlam : 0 < lam) (hx : 0 < x) :
    3 * lam * (((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) ^ 2) +
        ((-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam)) - x = 0 := by
  first
  | exact _root_.nonnegative_cubic_candidate_root_eq
  | exact _root_.nonnegative_cubic_candidate_root_eq (lam := lam) (x := x) (hlam := hlam) (hx := hx)
  | solve | apply _root_.nonnegative_cubic_candidate_root_eq <;> assumption
  | solve | symm; apply _root_.nonnegative_cubic_candidate_root_eq <;> assumption

#print axioms recovered_8

theorem recovered_9
    (lam x r u : ℝ) (hroot : 3 * lam * r ^ 2 + r - x = 0) :
    lam * u ^ 3 + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * r ^ 3 + (1 / 2 : ℝ) * (r - x) ^ 2) =
      (u - r) ^ 2 * (lam * (u + 2 * r) + 1 / 2) := by
  first
  | exact _root_.nonnegative_cubic_objective_gap
  | exact _root_.nonnegative_cubic_objective_gap (lam := lam) (x := x) (r := r) (u := u) (hroot := hroot)
  | solve | apply _root_.nonnegative_cubic_objective_gap <;> assumption
  | solve | symm; apply _root_.nonnegative_cubic_objective_gap <;> assumption

#print axioms recovered_9

theorem recovered_10
    (lam x : ℝ) (hlam : 0 < lam) :
    0 < (x + Real.sqrt (x ^ 2 + 4 * lam)) / 2 := by
  first
  | exact _root_.scalar_log_barrier_candidate_pos
  | exact _root_.scalar_log_barrier_candidate_pos (lam := lam) (x := x) (hlam := hlam)
  | solve | apply _root_.scalar_log_barrier_candidate_pos <;> assumption
  | solve | symm; apply _root_.scalar_log_barrier_candidate_pos <;> assumption

#print axioms recovered_10

theorem recovered_11
    (lam x : ℝ) (hlam : 0 < lam) :
    ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) ^ 2 -
        x * ((x + Real.sqrt (x ^ 2 + 4 * lam)) / 2) - lam = 0 := by
  first
  | exact _root_.scalar_log_barrier_candidate_root_eq
  | exact _root_.scalar_log_barrier_candidate_root_eq (lam := lam) (x := x) (hlam := hlam)
  | solve | apply _root_.scalar_log_barrier_candidate_root_eq <;> assumption
  | solve | symm; apply _root_.scalar_log_barrier_candidate_root_eq <;> assumption

#print axioms recovered_11

theorem recovered_12
    (lam x r u : ℝ) (hroot : r ^ 2 - x * r - lam = 0) (hu : 0 < u) (hr : 0 < r) :
    -lam * Real.log u + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (-lam * Real.log r + (1 / 2 : ℝ) * (r - x) ^ 2) =
      lam * ((u / r) - 1 - Real.log (u / r)) + (1 / 2 : ℝ) * (u - r) ^ 2 := by
  first
  | exact _root_.scalar_log_barrier_objective_gap
  | exact _root_.scalar_log_barrier_objective_gap (lam := lam) (x := x) (r := r) (u := u) (hroot := hroot) (hu := hu) (hr := hr)
  | solve | apply _root_.scalar_log_barrier_objective_gap <;> assumption
  | solve | symm; apply _root_.scalar_log_barrier_objective_gap <;> assumption

#print axioms recovered_12

theorem recovered_13 (mu x : ℝ) :
    prox[nonnegative_linear_penalty mu] x = {(x - mu)⁺} := by
  first
  | exact _root_.prox_nonnegative_linear_penalty_eq_singleton_posPart_sub
  | exact _root_.prox_nonnegative_linear_penalty_eq_singleton_posPart_sub (mu := mu) (x := x)
  | solve | apply _root_.prox_nonnegative_linear_penalty_eq_singleton_posPart_sub <;> assumption
  | solve | symm; apply _root_.prox_nonnegative_linear_penalty_eq_singleton_posPart_sub <;> assumption

#print axioms recovered_13

theorem recovered_14
    (lam x u : ℝ) (hx : lam < x) :
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |x - lam| + (1 / 2 : ℝ) * ((x - lam) - x) ^ 2) =
      (1 / 2 : ℝ) * (u - (x - lam)) ^ 2 + lam * (|u| - u) := by
  first
  | exact _root_.absolute_value_penalty_objective_gap_pos
  | exact _root_.absolute_value_penalty_objective_gap_pos (lam := lam) (x := x) (u := u) (hx := hx)
  | solve | apply _root_.absolute_value_penalty_objective_gap_pos <;> assumption
  | solve | symm; apply _root_.absolute_value_penalty_objective_gap_pos <;> assumption

#print axioms recovered_14

theorem recovered_15 (lam x u : ℝ) :
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |(0 : ℝ)| + (1 / 2 : ℝ) * ((0 : ℝ) - x) ^ 2) =
      (1 / 2 : ℝ) * u ^ 2 + lam * |u| - x * u := by
  first
  | exact _root_.absolute_value_penalty_objective_gap_mid
  | exact _root_.absolute_value_penalty_objective_gap_mid (lam := lam) (x := x) (u := u)
  | solve | apply _root_.absolute_value_penalty_objective_gap_mid <;> assumption
  | solve | symm; apply _root_.absolute_value_penalty_objective_gap_mid <;> assumption

#print axioms recovered_15

theorem recovered_16
    (lam x u : ℝ) (hx : x < -lam) :
    lam * |u| + (1 / 2 : ℝ) * (u - x) ^ 2 -
        (lam * |x + lam| + (1 / 2 : ℝ) * ((x + lam) - x) ^ 2) =
      (1 / 2 : ℝ) * (u - (x + lam)) ^ 2 + lam * (|u| + u) := by
  first
  | exact _root_.absolute_value_penalty_objective_gap_neg
  | exact _root_.absolute_value_penalty_objective_gap_neg (lam := lam) (x := x) (u := u) (hx := hx)
  | solve | apply _root_.absolute_value_penalty_objective_gap_neg <;> assumption
  | solve | symm; apply _root_.absolute_value_penalty_objective_gap_neg <;> assumption

#print axioms recovered_16

theorem recovered_17
    (lam : ℝ) (hlam : 0 ≤ lam) (x : ℝ) :
    prox[absolute_value_penalty lam] x = {𝒯[lam] x} := by
  first
  | exact _root_.prox_absolute_value_penalty_eq_singleton_soft_thresholding
  | exact _root_.prox_absolute_value_penalty_eq_singleton_soft_thresholding (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_absolute_value_penalty_eq_singleton_soft_thresholding <;> assumption
  | solve | symm; apply _root_.prox_absolute_value_penalty_eq_singleton_soft_thresholding <;> assumption

#print axioms recovered_17

theorem recovered_18
    (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    prox[nonnegative_cubic_penalty lam] x =
      {if 0 < x then (-1 + Real.sqrt (1 + 12 * lam * x)) / (6 * lam) else 0} := by
  first
  | exact _root_.prox_nonnegative_cubic_penalty_eq_singleton
  | exact _root_.prox_nonnegative_cubic_penalty_eq_singleton (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_nonnegative_cubic_penalty_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_nonnegative_cubic_penalty_eq_singleton <;> assumption

#print axioms recovered_18

theorem recovered_19
    (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    prox[(lam : EReal) • negative_log_barrier] x =
      {(x + Real.sqrt (x ^ 2 + 4 * lam)) / 2} := by
  first
  | exact _root_.prox_scalar_log_barrier_penalty_eq_singleton
  | exact _root_.prox_scalar_log_barrier_penalty_eq_singleton (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_scalar_log_barrier_penalty_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_scalar_log_barrier_penalty_eq_singleton <;> assumption

#print axioms recovered_19

theorem recovered_20
    (eta : ENNReal) (hfin : eta ≠ ⊤) (y : ℝ) :
    (0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)) ↔ y ∈ Set.Icc 0 eta.toReal := by
  first
  | exact _root_.nonnegative_interval_mem_iff_mem_Icc_toReal
  | exact _root_.nonnegative_interval_mem_iff_mem_Icc_toReal (eta := eta) (hfin := hfin) (y := y)
  | solve | apply _root_.nonnegative_interval_mem_iff_mem_Icc_toReal <;> assumption
  | solve | symm; apply _root_.nonnegative_interval_mem_iff_mem_Icc_toReal <;> assumption

#print axioms recovered_20

theorem recovered_21
    (b x u : ℝ) (hb : 0 ≤ b) (hu : u ∈ Set.Icc 0 b) :
    ((((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) - x) ^ 2) ≤ (u - x) ^ 2 := by
  first
  | exact _root_.nonnegative_interval_projection_gap
  | exact _root_.nonnegative_interval_projection_gap (b := b) (x := x) (u := u) (hb := hb) (hu := hu)
  | solve | apply _root_.nonnegative_interval_projection_gap <;> assumption
  | solve | symm; apply _root_.nonnegative_interval_projection_gap <;> assumption

#print axioms recovered_21

theorem recovered_22
    (b x u : ℝ) (hb : 0 ≤ b) (hu : u ∈ Set.Icc 0 b)
    (heq :
      (u - x) ^ 2 = ((((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) - x) ^ 2)) :
    u = ((Set.projIcc 0 b hb x : Set.Icc 0 b) : ℝ) := by
  first
  | exact _root_.nonnegative_interval_projection_eq_of_sq_eq
  | exact _root_.nonnegative_interval_projection_eq_of_sq_eq (b := b) (x := x) (u := u) (hb := hb) (hu := hu) (heq := heq)
  | solve | apply _root_.nonnegative_interval_projection_eq_of_sq_eq <;> assumption
  | solve | symm; apply _root_.nonnegative_interval_projection_eq_of_sq_eq <;> assumption

#print axioms recovered_22

theorem recovered_23 (x u : ℝ) (hu : 0 ≤ u) :
    ((max x 0 - x) ^ 2) ≤ (u - x) ^ 2 := by
  first
  | exact _root_.nonnegative_ray_projection_gap
  | exact _root_.nonnegative_ray_projection_gap (x := x) (u := u) (hu := hu)
  | solve | apply _root_.nonnegative_ray_projection_gap <;> assumption
  | solve | symm; apply _root_.nonnegative_ray_projection_gap <;> assumption

#print axioms recovered_23

theorem recovered_24
    (x u : ℝ) (hu : 0 ≤ u) (heq : (u - x) ^ 2 = (max x 0 - x) ^ 2) :
    u = max x 0 := by
  first
  | exact _root_.nonnegative_ray_projection_eq_of_sq_eq
  | exact _root_.nonnegative_ray_projection_eq_of_sq_eq (x := x) (u := u) (hu := hu) (heq := heq)
  | solve | apply _root_.nonnegative_ray_projection_eq_of_sq_eq <;> assumption
  | solve | symm; apply _root_.nonnegative_ray_projection_eq_of_sq_eq <;> assumption

#print axioms recovered_24

theorem recovered_25 (eta : ENNReal) (x : ℝ) :
    prox[extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (eta : EReal)}] x =
      {if htop : eta = ⊤ then max x 0 else min (max x 0) eta.toReal} := by
  first
  | exact _root_.prox_nonnegative_interval_indicator_eq_singleton
  | exact _root_.prox_nonnegative_interval_indicator_eq_singleton (eta := eta) (x := x)
  | solve | apply _root_.prox_nonnegative_interval_indicator_eq_singleton <;> assumption
  | solve | symm; apply _root_.prox_nonnegative_interval_indicator_eq_singleton <;> assumption

#print axioms recovered_25


end


end Recovery_F_81be1e11fd00f64c39a7af0f
