import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_24
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import ReasLib.Analysis.Convex.WeightedL1Box
import ReasLib.Analysis.Order.CoordinateBox
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_72d72a356523d3eab902d188





                                                                               

open WithLp
open scoped BigOperators

noncomputable section

section

variable {ι : Type*}

local notation "coord" => WithLp.equiv (2 : ENNReal) (ι → ℝ)
local notation "E" => EuclideanSpace ℝ ι

  
                                                                                              
                                                                                    
                                                                                               
                       

                                                                
                                                                                  

                                                                                                 
                                                                                                
                                                                                       
               
  


private theorem recovered_0
    (a : ENNReal) (t : ℝ) :
    (-((a : EReal)) ≤ (t : EReal) ∧ (t : EReal) ≤ (a : EReal)) ↔ ENNReal.ofReal |t| ≤ a := by
  first
  | exact _root_.mem_symmetricInterval_iff
  | exact _root_.mem_symmetricInterval_iff (a := a) (t := t)
  | solve | apply _root_.mem_symmetricInterval_iff <;> assumption
  | solve | symm; apply _root_.mem_symmetricInterval_iff <;> assumption

#print axioms recovered_0

private theorem recovered_1 (α : ι → ENNReal) (x : E) :
    x ∈
        (coord ⁻¹'
          Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set E) ↔
      ∀ i, ENNReal.ofReal |x i| ≤ α i := by
  first
  | exact _root_.mem_symmetricBox_iff
  | exact _root_.mem_symmetricBox_iff (α := α) (x := x)
  | solve | apply _root_.mem_symmetricBox_iff <;> assumption
  | solve | symm; apply _root_.mem_symmetricBox_iff <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (a : ENNReal) :
    IsClosed {t : ℝ | ENNReal.ofReal |t| ≤ a} := by
  first
  | exact _root_.isClosed_scalar_abs_le_ennreal
  | exact _root_.isClosed_scalar_abs_le_ennreal (a := a)
  | solve | apply _root_.isClosed_scalar_abs_le_ennreal <;> assumption
  | solve | symm; apply _root_.isClosed_scalar_abs_le_ennreal <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (a : ENNReal) :
    Convex ℝ {t : ℝ | ENNReal.ofReal |t| ≤ a} := by
  first
  | exact _root_.convex_scalar_abs_le_ennreal
  | exact _root_.convex_scalar_abs_le_ennreal (a := a)
  | solve | apply _root_.convex_scalar_abs_le_ennreal <;> assumption
  | solve | symm; apply _root_.convex_scalar_abs_le_ennreal <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (α : ι → ENNReal) :
    IsClosed {x : E | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
  first
  | exact _root_.isClosed_symmetric_abs_box
  | exact _root_.isClosed_symmetric_abs_box (α := α)
  | solve | apply _root_.isClosed_symmetric_abs_box <;> assumption
  | solve | symm; apply _root_.isClosed_symmetric_abs_box <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (α : ι → ENNReal) :
    Convex ℝ {x : E | ∀ i, ENNReal.ofReal |x i| ≤ α i} := by
  first
  | exact _root_.convex_symmetric_abs_box
  | exact _root_.convex_symmetric_abs_box (α := α)
  | solve | apply _root_.convex_symmetric_abs_box <;> assumption
  | solve | symm; apply _root_.convex_symmetric_abs_box <;> assumption

#print axioms recovered_5
variable [Fintype ι]

                                                                           

private theorem recovered_6
    (ω : ι → NNReal) (β : ℝ) :
    IsClosed {x : E | (∑ i, (ω i : ℝ) * |x i|) ≤ β} := by
  first
  | exact _root_.isClosed_weighted_l1_sublevel
  | exact _root_.isClosed_weighted_l1_sublevel (ω := ω) (β := β)
  | solve | apply _root_.isClosed_weighted_l1_sublevel <;> assumption
  | solve | symm; apply _root_.isClosed_weighted_l1_sublevel <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (ω : ι → NNReal) (β : ℝ) :
    Convex ℝ {x : E | (∑ i, (ω i : ℝ) * |x i|) ≤ β} := by
  first
  | exact _root_.convex_weighted_l1_sublevel
  | exact _root_.convex_weighted_l1_sublevel (ω := ω) (β := β)
  | solve | apply _root_.convex_weighted_l1_sublevel <;> assumption
  | solve | symm; apply _root_.convex_weighted_l1_sublevel <;> assumption

#print axioms recovered_7

def recovered_8
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) : Set E :=
  {x |
    (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧
      x ∈
        (coord ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set E)}

                                                                                                 
                                                                                    

example : @recovered_8 = (by first | exact @_root_.weighted_l1_box_constraint_set | (apply _root_.weighted_l1_box_constraint_set <;> assumption) | (intros; apply _root_.weighted_l1_box_constraint_set <;> assumption)) := rfl
#print axioms recovered_8

theorem recovered_9
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (x : E) :
    x ∈ weighted_l1_box_constraint_set ω α β ↔
      (∑ i, (ω i : ℝ) * |x i|) ≤ β ∧ ∀ i, ENNReal.ofReal |x i| ≤ α i := by
  first
  | exact _root_.mem_weighted_l1_box_constraint_set_iff
  | exact _root_.mem_weighted_l1_box_constraint_set_iff (ω := ω) (α := α) (β := β) (x := x)
  | solve | apply _root_.mem_weighted_l1_box_constraint_set_iff <;> assumption
  | solve | symm; apply _root_.mem_weighted_l1_box_constraint_set_iff <;> assumption

#print axioms recovered_9

theorem recovered_10
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) (hβ : 0 ≤ β) :
    (weighted_l1_box_constraint_set ω α β).Nonempty := by
  first
  | exact _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg
  | exact _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg (ω := ω) (α := α) (β := β) (hβ := hβ)
  | solve | apply _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_constraint_set_nonempty_of_nonneg <;> assumption

#print axioms recovered_10

theorem recovered_11
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    IsClosed (weighted_l1_box_constraint_set ω α β) := by
  first
  | exact _root_.weighted_l1_box_constraint_set_isClosed
  | exact _root_.weighted_l1_box_constraint_set_isClosed (ω := ω) (α := α) (β := β)
  | solve | apply _root_.weighted_l1_box_constraint_set_isClosed <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_constraint_set_isClosed <;> assumption

#print axioms recovered_11

theorem recovered_12
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    Convex ℝ (weighted_l1_box_constraint_set ω α β) := by
  first
  | exact _root_.weighted_l1_box_constraint_set_convex
  | exact _root_.weighted_l1_box_constraint_set_convex (ω := ω) (α := α) (β := β)
  | solve | apply _root_.weighted_l1_box_constraint_set_convex <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_constraint_set_convex <;> assumption

#print axioms recovered_12

def recovered_13
    (ω : ι → NNReal) (α : ι → ENNReal) : E → EReal :=
  fun x ↦
    ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
      extendedIndicator
        ((coord ⁻¹' Box[fun i ↦ -((α i : EReal)), fun i ↦ (α i : EReal)] : Set E)) x

                                                                                                 
                                                                                  
                                                                                                 
                        

example : @recovered_13 = (by first | exact @_root_.weighted_l1_box_penalty | (apply _root_.weighted_l1_box_penalty <;> assumption) | (intros; apply _root_.weighted_l1_box_penalty <;> assumption)) := rfl
#print axioms recovered_13

theorem recovered_14
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) :
    weighted_l1_box_penalty ω α x =
      ((∑ i, (ω i : ℝ) * |x i| : ℝ) : EReal) +
        extendedIndicator {y : E | ∀ i, ENNReal.ofReal |y i| ≤ α i} x := by
  first
  | exact _root_.weighted_l1_box_penalty_apply
  | exact _root_.weighted_l1_box_penalty_apply (ω := ω) (α := α) (x := x)
  | solve | apply _root_.weighted_l1_box_penalty_apply <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_penalty_apply <;> assumption

#print axioms recovered_14

theorem recovered_15
    (ω : ι → NNReal) (α : ι → ENNReal) (β : ℝ) :
    weighted_l1_box_constraint_set ω α β =
      (weighted_l1_box_penalty ω α) ⁻¹' Set.Iic (β : EReal) := by
  first
  | exact _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty
  | exact _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty (ω := ω) (α := α) (β := β)
  | solve | apply _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty <;> assumption
  | solve | symm; apply _root_.weighted_l1_box_constraint_set_eq_sublevel_weighted_l1_box_penalty <;> assumption

#print axioms recovered_15
end


end


end Recovery_F_72d72a356523d3eab902d188
