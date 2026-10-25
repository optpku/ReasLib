import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import ReasLib.Analysis.InnerProductSpace.MetricProjection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f7657779b217cf78b7b39f5c




                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

                                                                                               
                                                                                                
                                                                                             
                              

                                                                                         
                                                                   
                                   

def recovered_0 (S₁ S₂ : Set E)
    (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
    (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
    (x0 : S₂) : ℕ → S₂
  | 0 => x0
  | k + 1 =>
                                                                                              
                                                                         
      let xk :=
        alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
          hS₂_nonempty hS₂_closed hS₂_convex x0 k
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex (xk : E))


example : @recovered_0 = (by first | exact @_root_.alternating_projection_method | (apply _root_.alternating_projection_method <;> assumption) | (intros; apply _root_.alternating_projection_method <;> assumption)) := by
  funext E instNorm instInner instComplete S1 S2 hne1 hclosed1 hconvex1 hne2 hclosed2 hconvex2 x0 k
  cases k <;> rfl
#print axioms recovered_0
section

variable (S₁ S₂ : Set E)
variable (hS₁_nonempty : S₁.Nonempty) (hS₁_closed : IsClosed S₁) (hS₁_convex : Convex ℝ S₁)
variable (hS₂_nonempty : S₂.Nonempty) (hS₂_closed : IsClosed S₂) (hS₂_convex : Convex ℝ S₂)
variable (x0 : S₂)

local notation "x[" k "]" =>
  alternating_projection_method S₁ S₂ hS₁_nonempty hS₁_closed hS₁_convex
    hS₂_nonempty hS₂_closed hS₂_convex x0 k

                                                                                           
                                                                                          

theorem recovered_1 :
    x[0] = x0 := by
  first
  | exact _root_.alternating_projection_method_zero
  | solve | apply _root_.alternating_projection_method_zero <;> assumption
  | solve | symm; apply _root_.alternating_projection_method_zero <;> assumption

#print axioms recovered_1

theorem recovered_2 (k : ℕ) :
    x[k + 1] =
      metricProjection S₂ hS₂_nonempty hS₂_closed hS₂_convex
        (metricProjection S₁ hS₁_nonempty hS₁_closed hS₁_convex (x[k] : E)) := by
  first
  | exact _root_.alternating_projection_method_succ
  | exact _root_.alternating_projection_method_succ (k := k)
  | solve | apply _root_.alternating_projection_method_succ <;> assumption
  | solve | symm; apply _root_.alternating_projection_method_succ <;> assumption

#print axioms recovered_2
end

end


end


end Recovery_F_f7657779b217cf78b7b39f5c
