import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_3
import ReasLib.Analysis.Optimization.AbsoluteSymmetry
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_41f2e704a5b3428e823ea9e1



                                                                               

namespace Function

section

variable {ι : Type*}

                                                                                              
                                                                                                
                                                                                           
                                                                 
                                                                                            
                  

                                                                                             
                                                                            

def recovered_0 (x : ι → ℝ) : ι → NNReal :=
  Real.nnabs ∘ x

                                                                                               
                                                                                                  
                                                                       

example : @Function.recovered_0 = (by first | exact @_root_.Function.nnabs | (apply _root_.Function.nnabs <;> assumption) | (intros; apply _root_.Function.nnabs <;> assumption)) := rfl
#print axioms Function.recovered_0
abbrev nnabs := @Function.recovered_0

def recovered_1 (f : (ι → ℝ) → EReal) : Prop :=
  ∀ x, f x = f (|x|)


example : @Function.recovered_1 = (by first | exact @_root_.Function.IsAbsolutelySymmetric | (apply _root_.Function.IsAbsolutelySymmetric <;> assumption) | (intros; apply _root_.Function.IsAbsolutelySymmetric <;> assumption)) := rfl
#print axioms Function.recovered_1
abbrev IsAbsolutelySymmetric := @Function.recovered_1

@[simp] theorem recovered_2 (x : ι → ℝ) (i : ι) :
    nnabs x i = Real.nnabs (x i) := by
  first
  | exact _root_.Function.nnabs_apply
  | exact _root_.Function.nnabs_apply (x := x) (i := i)
  | solve | apply _root_.Function.nnabs_apply <;> assumption
  | solve | symm; apply _root_.Function.nnabs_apply <;> assumption

#print axioms Function.recovered_2

@[simp] theorem recovered_3 (x : ι → ℝ) : (fun i ↦ ((nnabs x i : NNReal) : ℝ)) = |x| := by
  first
  | exact _root_.Function.coe_nnabs
  | exact _root_.Function.coe_nnabs (x := x)
  | solve | apply _root_.Function.coe_nnabs <;> assumption
  | solve | symm; apply _root_.Function.coe_nnabs <;> assumption

#print axioms Function.recovered_3

@[simp] theorem recovered_4 (x : ι → ℝ) : nnabs (|x|) = nnabs x := by
  first
  | exact _root_.Function.nnabs_abs
  | exact _root_.Function.nnabs_abs (x := x)
  | solve | apply _root_.Function.nnabs_abs <;> assumption
  | solve | symm; apply _root_.Function.nnabs_abs <;> assumption

#print axioms Function.recovered_4

theorem recovered_5 (f : (ι → ℝ) → EReal) :
    IsAbsolutelySymmetric f ↔ ∃ g : (ι → NNReal) → EReal, f = g ∘ nnabs := by
  first
  | exact _root_.Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs
  | exact _root_.Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs (f := f)
  | solve | apply _root_.Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs <;> assumption
  | solve | symm; apply _root_.Function.isAbsolutelySymmetric_iff_exists_factor_through_nnabs <;> assumption

#print axioms Function.recovered_5
end

end Function



end Recovery_F_41f2e704a5b3428e823ea9e1
