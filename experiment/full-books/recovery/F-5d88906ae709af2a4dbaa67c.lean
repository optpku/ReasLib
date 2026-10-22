import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_64
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import ReasLib.Analysis.Optimization.AffineGradientMethod
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5d88906ae709af2a4dbaa67c




                                                                               

noncomputable section

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                                                                 
                                                                                               
                                                                                                  
                                                                                         
                                                                                                
                                                                                           
                                                                                              
                                                                                                  
                                   

                                                                                               
                                          

def recovered_0
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) : E →ᵃ[ℝ] E :=
  AffineMap.id ℝ E - (Lf2⁻¹ : ℝ) • A.toAffineMap +
    AffineMap.const ℝ E (-((Lf2⁻¹ : ℝ) • b))

                                                                                                 
                         
                                                              
                                   

example : @recovered_0 = (by first | exact @_root_.affine_gradient_step | (apply _root_.affine_gradient_step <;> assumption) | (intros; apply _root_.affine_gradient_step <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x : E) :
    affine_gradient_step A b Lf2 x =
      x - (Lf2⁻¹ : ℝ) • (A x + b) := by
  first
  | exact _root_.affine_gradient_step_apply
  | exact _root_.affine_gradient_step_apply (A := A) (b := b) (Lf2 := Lf2) (x := x)
  | solve | apply _root_.affine_gradient_step_apply <;> assumption
  | solve | symm; apply _root_.affine_gradient_step_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k)

                                                                        
                                                          

example : @recovered_2 = (by first | exact @_root_.affine_gradient_method | (apply _root_.affine_gradient_method <;> assumption) | (intros; apply _root_.affine_gradient_method <;> assumption)) := by
  funext E instAdd instModule A b L x0 k
  cases k <;> rfl
#print axioms recovered_2

theorem recovered_3
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) :
    affine_gradient_method A b Lf2 x0 =
      fun k ↦ Nat.iterate (affine_gradient_step A b Lf2) k x0 := by
  first
  | exact _root_.affine_gradient_method_def
  | exact _root_.affine_gradient_method_def (A := A) (b := b) (Lf2 := Lf2) (x0 := x0)
  | solve | apply _root_.affine_gradient_method_def <;> assumption
  | solve | symm; apply _root_.affine_gradient_method_def <;> assumption

#print axioms recovered_3

@[simp] theorem recovered_4
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) :
    affine_gradient_method A b Lf2 x0 0 = x0 := by
  first
  | exact _root_.affine_gradient_method_zero
  | exact _root_.affine_gradient_method_zero (A := A) (b := b) (Lf2 := Lf2) (x0 := x0)
  | solve | apply _root_.affine_gradient_method_zero <;> assumption
  | solve | symm; apply _root_.affine_gradient_method_zero <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) (k : ℕ) :
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_step A b Lf2 (affine_gradient_method A b Lf2 x0 k) := by
  first
  | exact _root_.affine_gradient_method_succ
  | exact _root_.affine_gradient_method_succ (A := A) (b := b) (Lf2 := Lf2) (x0 := x0) (k := k)
  | solve | apply _root_.affine_gradient_method_succ <;> assumption
  | solve | symm; apply _root_.affine_gradient_method_succ <;> assumption

#print axioms recovered_5

theorem recovered_6
    (A : E →ₗ[ℝ] E) (b : E) (Lf2 : PosReal) (x0 : E) (k : ℕ) :
    affine_gradient_method A b Lf2 x0 (k + 1) =
      affine_gradient_method A b Lf2 x0 k -
        (Lf2⁻¹ : ℝ) • (A (affine_gradient_method A b Lf2 x0 k) + b) := by
  first
  | exact _root_.affine_gradient_method_update
  | exact _root_.affine_gradient_method_update (A := A) (b := b) (Lf2 := Lf2) (x0 := x0) (k := k)
  | solve | apply _root_.affine_gradient_method_update <;> assumption
  | solve | symm; apply _root_.affine_gradient_method_update <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_5d88906ae709af2a4dbaa67c
