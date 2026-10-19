import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b69f4e072d623ef0d8b8515c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                                 
                                                                                             
                                                                                                 
                                                                                           
                                                                                             
                                                                                       

                                                                                               
                                                                                                 
                                                           

def recovered_0
    (g : E → EReal) (x0 : E) (c : PosReal) (x : ℕ → E) : Prop :=
  x 0 = x0 ∧ ∀ k : ℕ, x (k + 1) ∈ prox[((c : EReal) • g)] (x k)

                                                                                     

example : @recovered_0 = @_root_.is_proximal_point_trajectory := rfl
#print axioms recovered_0
abbrev is_proximal_point_trajectory := @recovered_0

theorem recovered_1
    {g : E → EReal} {x0 : E} {c : PosReal} {x : ℕ → E}
    (h : is_proximal_point_trajectory g x0 c x) :
    x 0 = x0 := by
  first
  | exact _root_.is_proximal_point_trajectory_zero
  | exact _root_.is_proximal_point_trajectory_zero (g := g) (x0 := x0) (c := c) (x := x) (h := h)
  | solve | apply _root_.is_proximal_point_trajectory_zero <;> assumption

#print axioms recovered_1
abbrev is_proximal_point_trajectory_zero := @recovered_1

theorem recovered_2
    {g : E → EReal} {x0 : E} {c : PosReal} {x : ℕ → E}
    (h : is_proximal_point_trajectory g x0 c x) (k : ℕ) :
    x (k + 1) ∈ prox[((c : EReal) • g)] (x k) := by
  first
  | exact _root_.is_proximal_point_trajectory_step
  | exact _root_.is_proximal_point_trajectory_step (g := g) (x0 := x0) (c := c) (x := x) (h := h) (k := k)
  | solve | apply _root_.is_proximal_point_trajectory_step <;> assumption

#print axioms recovered_2
abbrev is_proximal_point_trajectory_step := @recovered_2
section

variable [InnerProductSpace ℝ E] [ProperSpace E]

                                                                                                  
                                                                                          
                                                                                             
                               


private theorem recovered_3
    (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (c : PosReal) (x : E) :
    ∃ u : E, prox[((c : EReal) • g)] x = {u} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_12.0.scaled_prox_eq_singleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_12.0.scaled_prox_eq_singleton") (g := g) (c := c) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_12.0.scaled_prox_eq_singleton") <;> assumption

#print axioms recovered_3
abbrev scaled_prox_eq_singleton := @recovered_3
variable (g : E → EReal) [IsProperExtendedRealFunction g]
variable [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
variable (x0 : E) (c : PosReal)

                                                                                           
                             

def recovered_4 : E → E :=
  fun x ↦ Classical.choose <| scaled_prox_eq_singleton g c x

                                                                                            
                                                                                           
                                                                                                
                                                           


example : @recovered_4 = @_root_.proximal_point_operator := rfl
#print axioms recovered_4
abbrev proximal_point_operator := @recovered_4
open scoped ProximalPoint

                                                                                        
                                                                                              
                                                               
                                                                                                
                  

theorem recovered_5 (x : E) :
    prox[((c : EReal) • g)] x = {proxₚ[c, g] x} := by
  first
  | exact _root_.proximal_point_operator_eq_singleton
  | exact _root_.proximal_point_operator_eq_singleton (x := x)
  | solve | apply _root_.proximal_point_operator_eq_singleton <;> assumption

#print axioms recovered_5
abbrev proximal_point_operator_eq_singleton := @recovered_5

@[simp] theorem recovered_6 (x : E) :
    proxₚ[c, g] x ∈ prox[((c : EReal) • g)] x := by
  first
  | exact _root_.proximal_point_operator_mem
  | exact _root_.proximal_point_operator_mem (x := x)
  | solve | apply _root_.proximal_point_operator_mem <;> assumption

#print axioms recovered_6
abbrev proximal_point_operator_mem := @recovered_6

theorem recovered_7 (x : E) :
    IsMinOn
      (fun y : E ↦ g y + ((((1 / (2 * c) : ℝ) * ‖y - x‖ ^ (2 : ℕ)) : ℝ) : EReal))
      Set.univ
      (proxₚ[c, g] x) := by
  first
  | exact _root_.proximal_point_operator_isMinOn
  | exact _root_.proximal_point_operator_isMinOn (x := x)
  | solve | apply _root_.proximal_point_operator_isMinOn <;> assumption

#print axioms recovered_7
abbrev proximal_point_operator_isMinOn := @recovered_7

def recovered_8 : ℕ → E
  | 0 => x0
  | k + 1 => proxₚ[c, g] (_root_.proximal_point_method g x0 c k)

                                                                      
                                  

example : @recovered_8 = @_root_.proximal_point_method := by
  funext E instNorm instInner instProper g hproper hclosed hconvex x0 c k
  cases k <;> rfl
#print axioms recovered_8
abbrev proximal_point_method := @_root_.proximal_point_method

theorem recovered_9 :
    proximal_point_method g x0 c =
      fun k ↦ Nat.iterate (proxₚ[c, g]) k x0 := by
  first
  | exact _root_.proximal_point_method_def
  | solve | apply _root_.proximal_point_method_def <;> assumption

#print axioms recovered_9
abbrev proximal_point_method_def := @recovered_9

@[simp] theorem recovered_10 :
    proximal_point_method g x0 c 0 = x0 := by
  first
  | exact _root_.proximal_point_method_zero
  | solve | apply _root_.proximal_point_method_zero <;> assumption

#print axioms recovered_10
abbrev proximal_point_method_zero := @recovered_10

@[simp] theorem recovered_11 (k : ℕ) :
    proximal_point_method g x0 c (k + 1) =
      proxₚ[c, g] (proximal_point_method g x0 c k) := by
  first
  | exact _root_.proximal_point_method_succ
  | exact _root_.proximal_point_method_succ (k := k)
  | solve | apply _root_.proximal_point_method_succ <;> assumption

#print axioms recovered_11
abbrev proximal_point_method_succ := @recovered_11

theorem recovered_12 :
    is_proximal_point_trajectory g x0 c (proximal_point_method g x0 c) := by
  first
  | exact _root_.proximal_point_method_is_proximal_point_trajectory
  | solve | apply _root_.proximal_point_method_is_proximal_point_trajectory <;> assumption

#print axioms recovered_12
abbrev proximal_point_method_is_proximal_point_trajectory := @recovered_12
end

end


end


end Recovery_F_b69f4e072d623ef0d8b8515c
