import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_66
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c9bf0ee0dec94277e93960d7

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                              

                                                                               
                                                                                                
                             
                                                                                                
                                                                                  
                                                                                      
                                                        
                                                                                                
                                              
                                                          

               
                           
                                                        
                                     
                                              

            
                                                                             
                                                       
                                                                                  
                                               

                                                                                            
                                                                                                
                                                                                                  
                     

                                                                                        
                                                                                              
                                             
                                               


instance is_proximal_gradient_trajectory_with_stepsizes.recovered_1
    (f : E → ℝ) (g : E → EReal) (x : ℕ → E) (t : ℕ → PosReal) :
    CoeFun
      (is_proximal_gradient_trajectory_with_stepsizes f g x t)
      (fun _ ↦
        ∀ k : ℕ,
          DifferentiableAt ℝ f (x k) ∧
            x (k + 1) ∈ prox[(((t k : ℝ) : EReal) • g)] (x k - (t k : ℝ) • ∇ f (x k))) where
  coe h := h.step

                                                                                           
                                                                            

example : @is_proximal_gradient_trajectory_with_stepsizes.recovered_1 = (by first | exact @_root_.is_proximal_gradient_trajectory_with_stepsizes.instCoeFun | (apply _root_.is_proximal_gradient_trajectory_with_stepsizes.instCoeFun <;> assumption) | (intros; apply _root_.is_proximal_gradient_trajectory_with_stepsizes.instCoeFun <;> assumption)) := rfl
#print axioms is_proximal_gradient_trajectory_with_stepsizes.recovered_1

theorem recovered_2
    (f : E → ℝ) (g : E → EReal) (xk : E) (t : PosReal) :
    proximal_gradient_step f.toEReal g xk t⁻¹ =
      prox[(((t : ℝ) : EReal) • g)] (xk - (t : ℝ) • ∇ f xk) := by
  first
  | exact _root_.proximal_gradient_step_eq_stepsize_form
  | exact _root_.proximal_gradient_step_eq_stepsize_form (f := f) (g := g) (xk := xk) (t := t)
  | solve | apply _root_.proximal_gradient_step_eq_stepsize_form <;> assumption
  | solve | symm; apply _root_.proximal_gradient_step_eq_stepsize_form <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f : E → ℝ} {g : E → EReal} {x : ℕ → E} {t : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory_with_stepsizes f g x t) (k : ℕ) :
    DifferentiableAt ℝ f (x k) ∧
      x (k + 1) ∈ prox[(((t k : ℝ) : EReal) • g)] (x k - (t k : ℝ) • ∇ f (x k)) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_step
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_step (f := f) (g := g) (x := x) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_with_stepsizes_step <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_with_stepsizes_step <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f : E → ℝ} {g : E → EReal} {x : ℕ → E} {t : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory_with_stepsizes f g x t) (k : ℕ) :
    DifferentiableAt ℝ f (x k) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_differentiableAt
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_differentiableAt (f := f) (g := g) (x := x) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_with_stepsizes_differentiableAt <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_with_stepsizes_differentiableAt <;> assumption

#print axioms recovered_4

theorem recovered_5
    {f : E → ℝ} {g : E → EReal} {x : ℕ → E} {t : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory_with_stepsizes f g x t) (k : ℕ) :
    x (k + 1) ∈ prox[(((t k : ℝ) : EReal) • g)] (x k - (t k : ℝ) • ∇ f (x k)) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_prox
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_prox (f := f) (g := g) (x := x) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_prox <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_prox <;> assumption

#print axioms recovered_5
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                          
                                                                            

theorem recovered_6
    {f : E → ℝ} {g : E → EReal} {x : ℕ → E} {t : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory_with_stepsizes f g x t) (k : ℕ) :
    x (k + 1) ∈ proximal_gradient_step f.toEReal g (x k) (t k)⁻¹ := by
  first
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_step
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_step (f := f) (g := g) (x := x) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_step <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_with_stepsizes_mem_step <;> assumption

#print axioms recovered_6
omit [CompleteSpace E] in

private theorem recovered_7
    {f : E → ℝ} {x : E} (hdiff : DifferentiableAt ℝ f x) :
    is_differentiable_at f.toEReal x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.is_differentiable_at_toEReal_of_differentiableAt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.is_differentiable_at_toEReal_of_differentiableAt") (f := f) (x := x) (hdiff := hdiff)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.is_differentiable_at_toEReal_of_differentiableAt") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.is_differentiable_at_toEReal_of_differentiableAt") <;> assumption

#print axioms recovered_7

private theorem recovered_8 (t : PosReal) :
    (((t⁻¹ : PosReal) : ℝ) / 2) = 1 / (2 * (t : ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.reciprocal_stepsize_half_eq_inv_two_mul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.reciprocal_stepsize_half_eq_inv_two_mul") (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.reciprocal_stepsize_half_eq_inv_two_mul") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_8.0.reciprocal_stepsize_half_eq_inv_two_mul") <;> assumption

#print axioms recovered_8

theorem is_proximal_gradient_trajectory_with_stepsizes.recovered_9
    {f : E → ℝ} {g : E → EReal} {x : ℕ → E} {t : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory_with_stepsizes f g x t) :
    is_proximal_gradient_trajectory f.toEReal g x (fun k ↦ (t k)⁻¹) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes.toCurvatureTrajectory
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes.toCurvatureTrajectory (f := f) (g := g) (x := x) (t := t) (h := h)
  | solve | apply _root_.is_proximal_gradient_trajectory_with_stepsizes.toCurvatureTrajectory <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_with_stepsizes.toCurvatureTrajectory <;> assumption

#print axioms is_proximal_gradient_trajectory_with_stepsizes.recovered_9

theorem recovered_10
    {f : E → ℝ} {g : E → EReal} {xk xNext : E} {t : PosReal}
    (hdiff : DifferentiableAt ℝ f xk) :
    xNext ∈ proximal_gradient_step f.toEReal g xk t⁻¹ ↔
      IsMinOn
        (fun u ↦
          ((((f xk : ℝ) : EReal) + ((inner ℝ (∇ f xk) (u - xk) : ℝ) : EReal)) + g u) +
            ((((1 / (2 * (t : ℝ)) : ℝ) * ‖u - xk‖ ^ (2 : ℕ)) : ℝ) : EReal))
        Set.univ xNext := by
  first
  | exact _root_.mem_proximal_gradient_step_iff_isMinOn_stepsize_model
  | exact _root_.mem_proximal_gradient_step_iff_isMinOn_stepsize_model (f := f) (g := g) (xk := xk) (xNext := xNext) (t := t) (hdiff := hdiff)
  | solve | apply _root_.mem_proximal_gradient_step_iff_isMinOn_stepsize_model <;> assumption
  | solve | symm; apply _root_.mem_proximal_gradient_step_iff_isMinOn_stepsize_model <;> assumption

#print axioms recovered_10

theorem recovered_11
    {f : E → ℝ} {g : E → EReal} {x : ℕ → E} {t : ℕ → PosReal}
    (h : is_proximal_gradient_trajectory_with_stepsizes f g x t) (k : ℕ) :
    IsMinOn
      (fun u ↦
        ((((f (x k) : ℝ) : EReal) + ((inner ℝ (∇ f (x k)) (u - x k) : ℝ) : EReal)) + g u) +
          ((((1 / (2 * (t k : ℝ)) : ℝ) * ‖u - x k‖ ^ (2 : ℕ)) : ℝ) : EReal))
      Set.univ
      (x (k + 1)) := by
  first
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_isMinOn_step
  | exact _root_.is_proximal_gradient_trajectory_with_stepsizes_isMinOn_step (f := f) (g := g) (x := x) (t := t) (h := h) (k := k)
  | solve | apply _root_.is_proximal_gradient_trajectory_with_stepsizes_isMinOn_step <;> assumption
  | solve | symm; apply _root_.is_proximal_gradient_trajectory_with_stepsizes_isMinOn_step <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_c9bf0ee0dec94277e93960d7
