import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_750f573691e27c5040064fbe



                                                                               

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                     

def recovered_0 (f : E → EReal) (x : E) : E → EReal :=
  fun u ↦ f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal)

                                                                                            
           
                                                                                    

example : @recovered_0 = (by first | exact @_root_.proximal_objective | (apply _root_.proximal_objective <;> assumption) | (intros; apply _root_.proximal_objective <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (f : E → EReal) (x u : E) :
    proximal_objective f x u = f u + ((((1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.proximal_objective_apply
  | exact _root_.proximal_objective_apply (f := f) (x := x) (u := u)
  | solve | apply _root_.proximal_objective_apply <;> assumption
  | solve | symm; apply _root_.proximal_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2 (f : E → EReal) (x : E) : Set E :=
  {u | IsMinOn (proximal_objective f x) Set.univ u}


example : @recovered_2 = (by first | exact @_root_.prox | (apply _root_.prox <;> assumption) | (intros; apply _root_.prox <;> assumption)) := rfl
#print axioms recovered_2

                                                                                    
                                                                                      
                                                                                                   
       
@[simp]

theorem recovered_3 {f : E → EReal} {x u : E} :
    u ∈ prox[f] x ↔ IsMinOn (proximal_objective f x) Set.univ u := by
  first
  | exact _root_.mem_proximal_mapping_iff
  | exact _root_.mem_proximal_mapping_iff (f := f) (x := x) (u := u)
  | solve | apply _root_.mem_proximal_mapping_iff <;> assumption
  | solve | symm; apply _root_.mem_proximal_mapping_iff <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f g : E → EReal} {x y : E} {a c : ℝ} (ha : 0 < a)
    (hobj : ∀ u : E,
      proximal_objective f x u =
        ((a : ℝ) : EReal) * proximal_objective g y u + (c : EReal)) :
    prox[f] x = prox[g] y := by
  first
  | exact _root_.prox_eq_of_proximal_objective_eq_pos_mul_add_const
  | exact _root_.prox_eq_of_proximal_objective_eq_pos_mul_add_const (f := f) (g := g) (x := x) (y := y) (a := a) (c := c) (ha := ha) (hobj := hobj)
  | solve | apply _root_.prox_eq_of_proximal_objective_eq_pos_mul_add_const <;> assumption
  | solve | symm; apply _root_.prox_eq_of_proximal_objective_eq_pos_mul_add_const <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (f : E → EReal) (c : ℝ) :
    prox[fun y : E ↦ f y + (c : EReal)] = prox[f] := by
  first
  | exact _root_.prox_add_const
  | exact _root_.prox_add_const (f := f) (c := c)
  | solve | apply _root_.prox_add_const <;> assumption
  | solve | symm; apply _root_.prox_add_const <;> assumption

#print axioms recovered_5
end



end Recovery_F_750f573691e27c5040064fbe
