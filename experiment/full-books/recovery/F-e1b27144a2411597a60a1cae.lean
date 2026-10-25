import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_10
import ReasLib.Analysis.Optimization.PolyakStepsize
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_e1b27144a2411597a60a1cae



                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                              
                                                                                                
                                                                                            
                                                                                           
                  

                                                                                                 
                                                                                                 

def recovered_0 (f : E → EReal) (fOpt : ℝ) (x g : E) : ℝ :=
  if ‖g‖ = 0 then 1 else ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ)

                                                                                              
                                           
                                                                                               
       

example : @recovered_0 = (by first | exact @_root_.polyak_stepsize | (apply _root_.polyak_stepsize <;> assumption) | (intros; apply _root_.polyak_stepsize <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (f : E → EReal) (fOpt : ℝ) (x : E) :
    polyak_stepsize f fOpt x (0 : E) = 1 := by
  first
  | exact _root_.polyak_stepsize_zero
  | exact _root_.polyak_stepsize_zero (f := f) (fOpt := fOpt) (x := x)
  | solve | apply _root_.polyak_stepsize_zero <;> assumption
  | solve | symm; apply _root_.polyak_stepsize_zero <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (fOpt : ℝ) (x g : E) (hg : g ≠ 0) :
    polyak_stepsize f fOpt x g = ((f x).toReal - fOpt) / ‖g‖ ^ (2 : ℕ) := by
  first
  | exact _root_.polyak_stepsize_of_ne_zero
  | exact _root_.polyak_stepsize_of_ne_zero (f := f) (fOpt := fOpt) (x := x) (g := g) (hg := hg)
  | solve | apply _root_.polyak_stepsize_of_ne_zero <;> assumption
  | solve | symm; apply _root_.polyak_stepsize_of_ne_zero <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_e1b27144a2411597a60a1cae
