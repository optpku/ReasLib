import Lean
-- The original Mathlib umbrella is covered by the precise imports below.
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_1
import ReasLib.Optimization.Algorithms.GradientDescent.GradientMethod
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0a873e59ebf68980751f7b3e



                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                             
                                                                                            
                                                             

def recovered_0 (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => gradient_method f t x0 k - t k • ∇ f (gradient_method f t x0 k)

                                                                             
                                                                           

example : @recovered_0 = @_root_.gradient_method := by
  funext E instAdd instInner instFinite f t x0 k
  cases k <;> rfl
#print axioms recovered_0

theorem recovered_1 (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) :
    gradient_method f t x0 0 = x0 := by
  first
  | exact _root_.gradient_method_zero
  | exact _root_.gradient_method_zero (f := f) (t := t) (x0 := x0)
  | solve | apply _root_.gradient_method_zero <;> assumption

#print axioms recovered_1

theorem recovered_2 (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) (k : ℕ) :
    gradient_method f t x0 (k + 1) =
      gradient_method f t x0 k - t k • ∇ f (gradient_method f t x0 k) := by
  first
  | exact _root_.gradient_method_succ
  | exact _root_.gradient_method_succ (f := f) (t := t) (x0 := x0) (k := k)
  | solve | apply _root_.gradient_method_succ <;> assumption

#print axioms recovered_2
end


end


end Recovery_F_0a873e59ebf68980751f7b3e
