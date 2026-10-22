import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_92f204e61182fd79caa34a39






noncomputable section

universe u v

open scoped Gradient

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : ι) → PosReal}

                                                                                               
                                                                                               
                                                                                 
                                                                                                
                                                                                            
                                                                                        
                                                                                                  

namespace BlockProximalGradientAssumptions

variable [hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li]


local instance : DecidableEq ι := Classical.decEq ι

local notation "hcore" => hproblem.toIsBlockProximalGradientProblem
local notation "toPiLp" =>
  ContinuousLinearEquiv.symm (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei)

                                                                                          
                                                                                         

lemma recovered_1
    (j : ι) (v : PiLp 2 Ei) :
    (InnerProductSpace.toDualMap ℝ (PiLp 2 Ei) v).comp
        (((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.single ℝ Ei j)) =
      InnerProductSpace.toDualMap ℝ (Ei j) (v j) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.ambient_toDual_comp_single_eq_block_toDual
  | exact _root_.BlockProximalGradientAssumptions.ambient_toDual_comp_single_eq_block_toDual (j := j) (v := v)
  | solve | apply _root_.BlockProximalGradientAssumptions.ambient_toDual_comp_single_eq_block_toDual <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.ambient_toDual_comp_single_eq_block_toDual <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_1

lemma recovered_2
    (x : ((j : ι) → Ei j))
    (i : ι) :
    HasFDerivAt
      (fun y : Ei i ↦ WithLp.toLp 2 (block_coordinate_update x i (y - x i)))
      ((((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm.toContinuousLinearMap)).comp
        (ContinuousLinearMap.single ℝ Ei i))
      (x i) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.piLp_block_update_hasFDerivAt
  | exact _root_.BlockProximalGradientAssumptions.piLp_block_update_hasFDerivAt (x := x) (i := i)
  | solve | apply _root_.BlockProximalGradientAssumptions.piLp_block_update_hasFDerivAt <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.piLp_block_update_hasFDerivAt <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_2

lemma recovered_3
    (hprob : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    [∀ i, CompleteSpace (Ei i)] [∀ i, ProperSpace (Ei i)]
    (x : ((j : ι) → Ei j))
    (hx : x ∈ interior (effective_domain f))
    (i : ι) :
    (fderiv ℝ (fun z : PiLp 2 Ei ↦ (f z).toReal) (WithLp.toLp 2 x)).comp
        ((((PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).symm.toContinuousLinearMap)).comp
          (ContinuousLinearMap.single ℝ Ei i)) =
      InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.ambient_fderiv_comp_single_eq_block_toDual
  | exact _root_.BlockProximalGradientAssumptions.ambient_fderiv_comp_single_eq_block_toDual (hprob := hprob) (x := x) (hx := hx) (i := i)
  | solve | apply _root_.BlockProximalGradientAssumptions.ambient_fderiv_comp_single_eq_block_toDual <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.ambient_fderiv_comp_single_eq_block_toDual <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_3

lemma recovered_4
    (hprob : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    [∀ i, CompleteSpace (Ei i)] [∀ i, ProperSpace (Ei i)]
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f))
    (i : ι) :
    (∇ (fun z : PiLp 2 Ei ↦ (f z).toReal) (WithLp.toLp 2 x)) i =
      block_gradient i x := by
  first
  | exact _root_.BlockProximalGradientAssumptions.ambient_gradient_coordinate_eq_block_gradient
  | exact _root_.BlockProximalGradientAssumptions.ambient_gradient_coordinate_eq_block_gradient (hprob := hprob) (x := x) (hx := hx) (i := i)
  | solve | apply _root_.BlockProximalGradientAssumptions.ambient_gradient_coordinate_eq_block_gradient <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.ambient_gradient_coordinate_eq_block_gradient <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_4

theorem recovered_5
    (hprob : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    [∀ i, CompleteSpace (Ei i)] [∀ i, ProperSpace (Ei i)]
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f)) :
    HasGradientAt
      (fun z : PiLp 2 Ei ↦ (f z).toReal)
      (WithLp.toLp 2 (fun i ↦ block_gradient i x))
      (WithLp.toLp 2 x) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.ambientHasGradientAt_blockGradient
  | exact _root_.BlockProximalGradientAssumptions.ambientHasGradientAt_blockGradient (hprob := hprob) (x := x) (hx := hx)
  | solve | apply _root_.BlockProximalGradientAssumptions.ambientHasGradientAt_blockGradient <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.ambientHasGradientAt_blockGradient <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_5

lemma recovered_6
    (μ : PosReal) :
    ((((μ : EReal) • PiLp.separableSum g) : PiLp 2 Ei → EReal)) =
      PiLp.separableSum (fun j ↦ ((μ : EReal) • g j)) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.scaled_piLp_separableSum_eq_coordinatewise
  | exact _root_.BlockProximalGradientAssumptions.scaled_piLp_separableSum_eq_coordinatewise (μ := μ)
  | solve | apply _root_.BlockProximalGradientAssumptions.scaled_piLp_separableSum_eq_coordinatewise <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.scaled_piLp_separableSum_eq_coordinatewise <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_6

theorem recovered_7
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f))
    (i : ι) :
    hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) i =
      T[L; hcore] x i := by
  first
  | exact _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_apply
  | exact _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_apply (L := L) (x := x) (hx := hx) (i := i)
  | solve | apply _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_apply <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_apply <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_7

theorem recovered_8
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f))
    (i : ι) :
    hproblem.aggregate_gradient_mapping L (WithLp.toLp 2 x) i =
      G[L; hcore] x i := by
  first
  | exact _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_apply
  | exact _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_apply (L := L) (x := x) (hx := hx) (i := i)
  | solve | apply _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_apply <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_apply <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_8

theorem recovered_9
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f)) :
    hproblem.aggregate_prox_grad_operator L (WithLp.toLp 2 x) =
      WithLp.toLp 2 (fun i ↦ T[L; hcore] x i) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_tuple
  | exact _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_tuple (L := L) (x := x) (hx := hx)
  | solve | apply _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_tuple <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.prox_grad_operator_eq_block_partial_prox_grad_point_tuple <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_9

theorem recovered_10
    [∀ i, ProperSpace (Ei i)] [ProperSpace (PiLp 2 Ei)]
    (L : PosReal)
    (x : ((i : ι) → Ei i))
    (hx : x ∈ interior (effective_domain f)) :
    hproblem.aggregate_gradient_mapping L (WithLp.toLp 2 x) =
      WithLp.toLp 2 (fun i ↦ G[L; hcore] x i) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_tuple
  | exact _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_tuple (L := L) (x := x) (hx := hx)
  | solve | apply _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_tuple <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.gradient_mapping_eq_block_partial_gradient_mapping_tuple <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_10
end BlockProximalGradientAssumptions

end


end


end Recovery_F_92f204e61182fd79caa34a39
