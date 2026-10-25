import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Algorithm_8_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import ReasLib.Analysis.Optimization.GreedyProjection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_69021fe580d27176c3759c8c




                                                                               

universe u

noncomputable section

section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {m : ℕ}

                                                                                               
                                                                                                 
                                                                                             
                                                                                           
                                                                                              
                          

                                                                                                 
                                                                                                  
                                                                 

def recovered_0 (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
                                                                                                    
                                                                          
      let xk := greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k
      let ik := i k xk
      metricProjection (S ik) (hS_nonempty ik) (hS_closed ik) (hS_convex ik) xk

                                                                                                
                                                                                   
                                                          

example : @recovered_0 = (by first | exact @_root_.greedy_projection_method | (apply _root_.greedy_projection_method <;> assumption) | (intros; apply _root_.greedy_projection_method <;> assumption)) := by
  funext E instNorm instInner instComplete m S hne hclosed hconvex i x0 k
  cases k <;> rfl
#print axioms recovered_0

def recovered_1 (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) : Prop :=
  ∀ k,
    let xk := greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k
    ∀ j : Fin m, infDist xk (S j) ≤ infDist xk (S (i k xk))

                                                                                      
                                                                             

example : @recovered_1 = (by first | exact @_root_.greedy_projection_method_is_admissible | (apply _root_.greedy_projection_method_is_admissible <;> assumption) | (intros; apply _root_.greedy_projection_method_is_admissible <;> assumption)) := rfl
#print axioms recovered_1

theorem recovered_2 (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) :
    greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 0 = x0 := by
  first
  | exact _root_.greedy_projection_method_zero
  | exact _root_.greedy_projection_method_zero (S := S) (hS_nonempty := hS_nonempty) (hS_closed := hS_closed) (hS_convex := hS_convex) (i := i) (x0 := x0)
  | solve | apply _root_.greedy_projection_method_zero <;> assumption
  | solve | symm; apply _root_.greedy_projection_method_zero <;> assumption

#print axioms recovered_2

theorem recovered_3 (S : Fin m → Set E)
    (hS_nonempty : ∀ j, (S j).Nonempty) (hS_closed : ∀ j, IsClosed (S j))
    (hS_convex : ∀ j, Convex ℝ (S j)) (i : ℕ → E → Fin m) (x0 : E) (k : ℕ) :
    greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 (k + 1) =
      metricProjection
        (S (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_nonempty (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_closed (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (hS_convex (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)))
        (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k) := by
  first
  | exact _root_.greedy_projection_method_succ
  | exact _root_.greedy_projection_method_succ (S := S) (hS_nonempty := hS_nonempty) (hS_closed := hS_closed) (hS_convex := hS_convex) (i := i) (x0 := x0) (k := k)
  | solve | apply _root_.greedy_projection_method_succ <;> assumption
  | solve | symm; apply _root_.greedy_projection_method_succ <;> assumption

#print axioms recovered_3

theorem recovered_4
    {S : Fin m → Set E} {hS_nonempty : ∀ j, (S j).Nonempty}
    {hS_closed : ∀ j, IsClosed (S j)} {hS_convex : ∀ j, Convex ℝ (S j)}
    {i : ℕ → E → Fin m} {x0 : E}
    (h : greedy_projection_method_is_admissible S hS_nonempty hS_closed hS_convex i x0)
    (k : ℕ) (j : Fin m) :
    infDist (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k) (S j) ≤
      infDist (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k)
        (S (i k (greedy_projection_method S hS_nonempty hS_closed hS_convex i x0 k))) := by
  first
  | exact _root_.greedy_projection_method_selected_set_farthest
  | exact _root_.greedy_projection_method_selected_set_farthest (S := S) (hS_nonempty := hS_nonempty) (hS_closed := hS_closed) (hS_convex := hS_convex) (i := i) (x0 := x0) (h := h) (k := k) (j := j)
  | solve | apply _root_.greedy_projection_method_selected_set_farthest <;> assumption
  | solve | symm; apply _root_.greedy_projection_method_selected_set_farthest <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_69021fe580d27176c3759c8c
