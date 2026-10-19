import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_570071b17c6957b63032bf7c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







                                                                               

open scoped TwoSidedSoftThreshold

                                                                                             
                                                                   

private theorem recovered_0
    (α : ENNReal) (t : ℝ) :
    extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| =
      extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.extendedIndicator_abs_eq_box_indicator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.extendedIndicator_abs_eq_box_indicator") (α := α) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.extendedIndicator_abs_eq_box_indicator") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    (μ : NNReal) (α : ENNReal) :
    truncated_linear_penalty (μ : ℝ) α ∘ abs =
      absoluteValueBoxPenalty μ α := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.truncated_linear_penalty_comp_abs_eq_absolute_value_box_penalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.truncated_linear_penalty_comp_abs_eq_absolute_value_box_penalty") (μ := μ) (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.truncated_linear_penalty_comp_abs_eq_absolute_value_box_penalty") <;> assumption

#print axioms recovered_1

private theorem recovered_2 (x : ℝ) :
    (((SignType.sign x : SignType) : ℝ)) = Real.sign x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.signTypeSignCoe_eq_realSign")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.signTypeSignCoe_eq_realSign") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.signTypeSignCoe_eq_realSign") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (lam : NNReal) (x : ℝ) :
    |𝒯[(lam : ℝ)] x| = max (|x| - (lam : ℝ)) 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.absSoftThresholding_eq_posPart_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.absSoftThresholding_eq_posPart_sub") (lam := lam) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.absSoftThresholding_eq_posPart_sub") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (lam : NNReal) (x : ℝ) :
    𝒯[(lam : ℝ)] x = |𝒯[(lam : ℝ)] x| * Real.sign x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.softThresholding_eq_abs_mul_realSign")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.softThresholding_eq_abs_mul_realSign") (lam := lam) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.softThresholding_eq_abs_mul_realSign") <;> assumption

#print axioms recovered_4
section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                         
                                                                                     

                                                                                
                                                                                             
                                                    
                                                                                               
                                               
                                                                                                 
                                      

                                                                                                
                                                                                              
                                                                                           
                                                                                         
  

                                                                                            
                                                            

theorem recovered_5
    (ω : ι → NNReal) (α : ι → ENNReal) :
    weighted_l1_box_penalty ω α =
      PiLp.separableSum
        (fun i ↦ absoluteValueBoxPenalty (ω i) (α i)) := by
  first
  | exact _root_.weighted_l1_box_penalty_eq_separableSum_absoluteValueBoxPenalty
  | exact _root_.weighted_l1_box_penalty_eq_separableSum_absoluteValueBoxPenalty (ω := ω) (α := α)
  | solve | apply _root_.weighted_l1_box_penalty_eq_separableSum_absoluteValueBoxPenalty <;> assumption

#print axioms recovered_5
section

omit [Fintype ι]

                                                                                                
                        

private theorem recovered_6
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) (i : ι) :
    𝓢[ω, α] x i =
      if α i = ⊤ then
        𝒯[(ω i : ℝ)] (x i)
      else
        min |𝒯[(ω i : ℝ)] (x i)| (α i).toReal * Real.sign (x i) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.twoSidedSoftThreshold_apply_eq_scalar_box_display")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.twoSidedSoftThreshold_apply_eq_scalar_box_display") (ω := ω) (α := α) (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.twoSidedSoftThreshold_apply_eq_scalar_box_display") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) (i : ι) :
    prox[truncated_linear_penalty (ω i) (α i) ∘ abs] (x i) =
      {𝓢[ω, α] x i} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.prox_coordinate_truncated_linear_penalty_comp_abs_eq_singleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.prox_coordinate_truncated_linear_penalty_comp_abs_eq_singleton") (ω := ω) (α := α) (x := x) (i := i)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_23.0.prox_coordinate_truncated_linear_penalty_comp_abs_eq_singleton") <;> assumption

#print axioms recovered_7
end

                                                        
                                                                           
                                                                                              
                                                                                              
                                  
                                                                                              
                                                                                               
                             
                                 
                                                                             

theorem recovered_8
    (ω : ι → NNReal) (α : ι → ENNReal) (x : E) :
    prox[weighted_l1_box_penalty ω α] x =
      {𝓢[ω, α] x} := by
  first
  | exact _root_.prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold
  | exact _root_.prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold (ω := ω) (α := α) (x := x)
  | solve | apply _root_.prox_weighted_l1_box_penalty_eq_singleton_twoSidedSoftThreshold <;> assumption

#print axioms recovered_8
end



end Recovery_F_570071b17c6957b63032bf7c
