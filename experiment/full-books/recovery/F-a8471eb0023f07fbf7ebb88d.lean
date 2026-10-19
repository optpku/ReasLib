import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a8471eb0023f07fbf7ebb88d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name















                                                                               

noncomputable section

attribute [local instance] Classical.propDecidable

                                                                                 
                                                                                             
                                                  

                                                                      
                                                          
                                                                                       
            

                                                                                            
                                              

                                                                          

def recovered_0 (lam : NNReal) (α : ENNReal) : ℝ → EReal :=
  fun t ↦ ((lam : ℝ) * |t| : ℝ) + extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t

                                                                                                
                 

example : @recovered_0 = @_root_.absoluteValueBoxPenalty := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (lam : NNReal) (α : ENNReal) (x : ℝ) :
    absoluteValueBoxPenalty lam α x =
      ((lam : ℝ) * |x| : ℝ) + extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} x := by
  first
  | exact _root_.absoluteValueBoxPenalty_apply
  | exact _root_.absoluteValueBoxPenalty_apply (lam := lam) (α := α) (x := x)
  | solve | apply _root_.absoluteValueBoxPenalty_apply <;> assumption

#print axioms recovered_1

private theorem recovered_2 (x : ℝ) :
    (((SignType.sign x : SignType) : ℝ)) = Real.sign x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.signTypeSignCoe_eq_realSign")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.signTypeSignCoe_eq_realSign") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.signTypeSignCoe_eq_realSign") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (α : ENNReal) (t : ℝ) :
    extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| =
      extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.extendedIndicator_nonnegativeIntervalAbs_eq_absoluteValueBoxIndicator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.extendedIndicator_nonnegativeIntervalAbs_eq_absoluteValueBoxIndicator") (α := α) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.extendedIndicator_nonnegativeIntervalAbs_eq_absoluteValueBoxIndicator") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (lam : NNReal) (x : ℝ) :
    |𝒯[(lam : ℝ)] x| = max (|x| - (lam : ℝ)) 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.absSoftThresholding_eq_posPart_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.absSoftThresholding_eq_posPart_sub") (lam := lam) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.absSoftThresholding_eq_posPart_sub") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (lam : NNReal) (x : ℝ) :
    𝒯[(lam : ℝ)] x = |𝒯[(lam : ℝ)] x| * Real.sign x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.softThresholding_eq_abs_mul_realSign")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.softThresholding_eq_abs_mul_realSign") (lam := lam) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.softThresholding_eq_abs_mul_realSign") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (lam : NNReal) (α : ENNReal) :
    absoluteValueBoxPenalty lam α = truncated_linear_penalty (lam : ℝ) α ∘ abs := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.absoluteValueBoxPenalty_eq_truncatedLinearPenalty_comp_abs")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.absoluteValueBoxPenalty_eq_truncatedLinearPenalty_comp_abs") (lam := lam) (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.absoluteValueBoxPenalty_eq_truncatedLinearPenalty_comp_abs") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (lam : NNReal) (α : ENNReal) :
    IsProperExtendedRealFunction (truncated_linear_penalty (lam : ℝ) α) ∧
      LowerSemicontinuous (truncated_linear_penalty (lam : ℝ) α) ∧
      is_convex_function (truncated_linear_penalty (lam : ℝ) α) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.truncatedLinearPenalty_proper_closed_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.truncatedLinearPenalty_proper_closed_convex") (lam := lam) (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.truncatedLinearPenalty_proper_closed_convex") <;> assumption

#print axioms recovered_7

private theorem recovered_8
    (lam : NNReal) (α : ENNReal) {t : ℝ} (ht : t < 0) :
    truncated_linear_penalty (lam : ℝ) α t = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.truncatedLinearPenalty_eq_top_of_neg")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.truncatedLinearPenalty_eq_top_of_neg") (lam := lam) (α := α) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.truncatedLinearPenalty_eq_top_of_neg") <;> assumption

#print axioms recovered_8

private theorem recovered_9
    {x a : ℝ} (hx : x ≠ 0) :
    (a / |x|) * x = a * Real.sign x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.div_abs_mul_eq_mul_realSign")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.div_abs_mul_eq_mul_realSign") (x := x) (a := a) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_22.0.div_abs_mul_eq_mul_realSign") <;> assumption

#print axioms recovered_9

theorem recovered_10
    (lam : NNReal) (α : ENNReal) (x : ℝ) :
    prox[absoluteValueBoxPenalty lam α] x =
      {if α = ⊤ then
         𝒯[(lam : ℝ)] x
       else
         min |𝒯[(lam : ℝ)] x| α.toReal * Real.sign x} := by
  first
  | exact _root_.prox_absolute_value_box_penalty_eq_singleton
  | exact _root_.prox_absolute_value_box_penalty_eq_singleton (lam := lam) (α := α) (x := x)
  | solve | apply _root_.prox_absolute_value_box_penalty_eq_singleton <;> assumption

#print axioms recovered_10


end


end Recovery_F_a8471eb0023f07fbf7ebb88d
