import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Algorithm_14_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c55506fae82c7f79591910b9





                                                                               

noncomputable section

universe v

open scoped Gradient

section

variable {p : ℕ} {Ei : Fin p → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]

local notation "BlockSpace" => PiLp (2 : ENNReal) Ei

                                                                                                
                                                                                             
                        

                                                                                             
                                                                       
                                     

                                                     
                                                                                          
                                                                                         
                                                                                        
                                                        
                                                                                     
                                                                                             
                                                    

                                                                                        
                                                                                              
                                         

                                                                                                  
                                                                                                 
                             

def recovered_0
    (F : BlockSpace → EReal) (xk z : BlockSpace) (i : Fin p) : Set BlockSpace :=
  {xNext | ∃ y : Ei i, IsMinOn (fun y ↦ F (z + 𝒰[i] (y - xk i))) Set.univ y ∧
      xNext = z + 𝒰[i] (y - xk i)}

                                                                                         
                                                                                                
                                 
                                                                                            
                                                                        
                                 

example : @recovered_0 = @_root_.alternating_minimization_block_step := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {F : BlockSpace → EReal} {xk z xNext : BlockSpace} {i : Fin p} :
    xNext ∈ alternating_minimization_block_step F xk z i ↔
      ∃ y : Ei i,
        IsMinOn (fun y ↦ F (z + 𝒰[i] (y - xk i))) Set.univ y ∧
          xNext = z + 𝒰[i] (y - xk i) := by
  first
  | exact _root_.mem_alternating_minimization_block_step_iff
  | exact _root_.mem_alternating_minimization_block_step_iff (F := F) (xk := xk) (z := z) (xNext := xNext) (i := i)
  | solve | apply _root_.mem_alternating_minimization_block_step_iff <;> assumption

#print axioms recovered_1


instance recovered_3
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    [h : is_alternating_minimization_alternative_trajectory F x0 x xAux] :
    Fact
      (x 0 = x0 ∧
        ∀ k : ℕ,
          xAux k 0 = x k ∧
            (∀ i : Fin p,
              xAux k i.succ ∈
                alternating_minimization_block_step F (x k) (xAux k i.castSucc) i) ∧
            x (k + 1) = xAux k (Fin.last p)) where
  out := ⟨h.zero_eq, fun k ↦ ⟨h.start_eq k, h.block_mem k, h.terminal_eq k⟩⟩

                                                                             
                                                                    
                                                                                               
                     

example : @recovered_3 = @_root_.instFactAlternatingMinimizationAlternativeTrajectoryClauses := rfl
#print axioms recovered_3

theorem recovered_4
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux) :
    x 0 = x0 := by
  first
  | exact _root_.is_alternating_minimization_alternative_trajectory_zero
  | exact _root_.is_alternating_minimization_alternative_trajectory_zero (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h)
  | solve | apply _root_.is_alternating_minimization_alternative_trajectory_zero <;> assumption

#print axioms recovered_4

theorem recovered_5
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux) (k : ℕ) :
    xAux k 0 = x k ∧
      (∀ i : Fin p,
        xAux k i.succ ∈
          alternating_minimization_block_step F (x k) (xAux k i.castSucc) i) ∧
      x (k + 1) = xAux k (Fin.last p) := by
  first
  | exact _root_.is_alternating_minimization_alternative_trajectory_step
  | exact _root_.is_alternating_minimization_alternative_trajectory_step (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h) (k := k)
  | solve | apply _root_.is_alternating_minimization_alternative_trajectory_step <;> assumption

#print axioms recovered_5

theorem recovered_6
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux)
    (k : ℕ) (i : Fin p) :
    xAux k i.castSucc i = x k i := by
  first
  | exact _root_.alternative_trajectory_coordinate_before_own_update
  | exact _root_.alternative_trajectory_coordinate_before_own_update (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h) (k := k) (i := i)
  | solve | apply _root_.alternative_trajectory_coordinate_before_own_update <;> assumption

#print axioms recovered_6

theorem recovered_7
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux)
    (k : ℕ) (i : Fin p) :
    xAux k (Fin.last p) i = xAux k i.succ i := by
  first
  | exact _root_.alternative_trajectory_coordinate_preserved_to_last
  | exact _root_.alternative_trajectory_coordinate_preserved_to_last (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h) (k := k) (i := i)
  | solve | apply _root_.alternative_trajectory_coordinate_preserved_to_last <;> assumption

#print axioms recovered_7

theorem recovered_8
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux)
    (k : ℕ) (i : Fin p) {y : Ei i}
    (hyEq : xAux k i.succ = xAux k i.castSucc + 𝒰[i] (y - x k i)) :
    y = x (k + 1) i := by
  first
  | exact _root_.alternative_trajectory_updated_value_eq_next_coordinate
  | exact _root_.alternative_trajectory_updated_value_eq_next_coordinate (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h) (k := k) (i := i) (y := y) (hyEq := hyEq)
  | solve | apply _root_.alternative_trajectory_updated_value_eq_next_coordinate <;> assumption

#print axioms recovered_8

theorem recovered_9
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux)
    (k : ℕ) (i : Fin (p + 1)) :
    xAux k i = alternating_minimization_auxiliary_iterate x k i := by
  first
  | exact _root_.is_alternating_minimization_alternative_trajectory_auxiliary_iterate
  | exact _root_.is_alternating_minimization_alternative_trajectory_auxiliary_iterate (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h) (k := k) (i := i)
  | solve | apply _root_.is_alternating_minimization_alternative_trajectory_auxiliary_iterate <;> assumption

#print axioms recovered_9

lemma recovered_10
    {x : ℕ → BlockSpace} (k : ℕ) (i : Fin p) (y : Ei i) :
    alternating_minimization_auxiliary_iterate x k i.castSucc + 𝒰[i] (y - x k i) =
      WithLp.toLp 2
        (alternating_minimization_partial_state
          (fun j ↦ x k j)
          (fun j ↦ x (k + 1) j)
          i
          y) := by
  first
  | exact _root_.explicit_block_update_eq_partial_state
  | exact _root_.explicit_block_update_eq_partial_state (x := x) (k := k) (i := i) (y := y)
  | solve | apply _root_.explicit_block_update_eq_partial_state <;> assumption

#print axioms recovered_10

theorem recovered_11
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux) (k : ℕ) (i : Fin p) :
    IsMinOn
      (alternating_minimization_block_objective
        (fun z : (j : Fin p) → Ei j ↦ F (WithLp.toLp 2 z))
        (fun j ↦ x k j)
        (fun j ↦ x (k + 1) j)
        i)
      Set.univ
      (x (k + 1) i) := by
  first
  | exact _root_.is_alternating_minimization_alternative_trajectory_block_isMinOn
  | exact _root_.is_alternating_minimization_alternative_trajectory_block_isMinOn (F := F) (x0 := x0) (x := x) (xAux := xAux) (h := h) (k := k) (i := i)
  | solve | apply _root_.is_alternating_minimization_alternative_trajectory_block_isMinOn <;> assumption

#print axioms recovered_11

theorem recovered_12
    {F : BlockSpace → EReal} {x0 : BlockSpace} {x : ℕ → BlockSpace}
    {xAux : ℕ → Fin (p + 1) → BlockSpace}
    (hx0 : x0 ∈ effective_domain F)
    (h : is_alternating_minimization_alternative_trajectory F x0 x xAux) :
    is_alternating_minimization_trajectory
      (fun z : (i : Fin p) → Ei i ↦ F (WithLp.toLp 2 z))
      (fun k i ↦ x k i) := by
  first
  | exact _root_.is_alternating_minimization_alternative_trajectory_toTrajectory
  | exact _root_.is_alternating_minimization_alternative_trajectory_toTrajectory (F := F) (x0 := x0) (x := x) (xAux := xAux) (hx0 := hx0) (h := h)
  | solve | apply _root_.is_alternating_minimization_alternative_trajectory_toTrajectory <;> assumption

#print axioms recovered_12
end


end


end Recovery_F_c55506fae82c7f79591910b9
