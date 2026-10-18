import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.PrefixState
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9804d3caf46be605484858b5





universe u

open Filter
open scoped Topology

section

variable {p : ℕ} {Ei : Fin p → Type u}

                                                                                                  
                                         

                                                                                                 
                                                                     
                                                                                          
                                                                                               
                                    

                                                                                   
                                                                                                  
                       
                                                                                                
                                                   
                                                                           
                                                
                                                                      
                                                                              

                                                                                     
                                                                                             

section

variable [∀ i, PseudoMetricSpace (Ei i)]

                                                                                                 
                                                                

abbrev recovered_0
    (x : ℕ → (i : Fin p) → Ei i) (k n : ℕ) : (i : Fin p) → Ei i :=
  fun j ↦ if j.1 < n then x (k + 1) j else x k j


example : @recovered_0 = @_root_.alternating_minimization_prefix_state := rfl
#print axioms recovered_0
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                      

@[simp] theorem recovered_1
    (x : ℕ → (i : Fin p) → Ei i) (k : ℕ) :
    alternating_minimization_prefix_state x k 0 = x k := by
  first
  | exact _root_.alternating_minimization_prefix_state_zero
  | exact _root_.alternating_minimization_prefix_state_zero (x := x) (k := k)
  | solve | apply _root_.alternating_minimization_prefix_state_zero <;> assumption

#print axioms recovered_1
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                    

@[simp] theorem recovered_2
    (x : ℕ → (i : Fin p) → Ei i) (k : ℕ) :
    alternating_minimization_prefix_state x k p = x (k + 1) := by
  first
  | exact _root_.alternating_minimization_prefix_state_last
  | exact _root_.alternating_minimization_prefix_state_last (x := x) (k := k)
  | solve | apply _root_.alternating_minimization_prefix_state_last <;> assumption

#print axioms recovered_2
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                                  
                                                

theorem recovered_3
    (x : ℕ → (i : Fin p) → Ei i) (k : ℕ) (i : Fin p) :
    alternating_minimization_prefix_state x k i.1 =
      alternating_minimization_partial_state (x k) (x (k + 1)) i (x k i) := by
  first
  | exact _root_.alternating_minimization_prefix_state_old_eq_partial_state
  | exact _root_.alternating_minimization_prefix_state_old_eq_partial_state (x := x) (k := k) (i := i)
  | solve | apply _root_.alternating_minimization_prefix_state_old_eq_partial_state <;> assumption

#print axioms recovered_3
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                                
                                                               

theorem recovered_4
    (x : ℕ → (i : Fin p) → Ei i) (k : ℕ) (i : Fin p) :
    alternating_minimization_prefix_state x k (i.1 + 1) =
      alternating_minimization_partial_state (x k) (x (k + 1)) i (x (k + 1) i) := by
  first
  | exact _root_.alternating_minimization_prefix_state_new_eq_partial_state
  | exact _root_.alternating_minimization_prefix_state_new_eq_partial_state (x := x) (k := k) (i := i)
  | solve | apply _root_.alternating_minimization_prefix_state_new_eq_partial_state <;> assumption

#print axioms recovered_4
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                                
                                                                             

theorem recovered_5
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x) :
    ∀ k : ℕ, x k ∈ effective_domain F →
      ∀ n ≤ p,
        alternating_minimization_prefix_state x k n ∈ effective_domain F ∧
          F (alternating_minimization_prefix_state x k n) ≤ F (x k) := by
  first
  | exact _root_.alternating_minimization_prefix_state_mem_effective_domain_and_le
  | exact _root_.alternating_minimization_prefix_state_mem_effective_domain_and_le (F := F) (x := x) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_prefix_state_mem_effective_domain_and_le <;> assumption

#print axioms recovered_5
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                                  
                           

theorem recovered_6
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x) :
    ∀ k : ℕ, x k ∈ effective_domain F := by
  first
  | exact _root_.alternating_minimization_iterate_mem_effective_domain
  | exact _root_.alternating_minimization_iterate_mem_effective_domain (F := F) (x := x) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_iterate_mem_effective_domain <;> assumption

#print axioms recovered_6
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                        
             

theorem recovered_7
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x) (k : ℕ) :
    F (x (k + 1)) ≤ F (x k) := by
  first
  | exact _root_.alternating_minimization_objective_nonincreasing
  | exact _root_.alternating_minimization_objective_nonincreasing (F := F) (x := x) (htraj := htraj) (k := k)
  | solve | apply _root_.alternating_minimization_objective_nonincreasing <;> assumption

#print axioms recovered_7
omit [∀ i, PseudoMetricSpace (Ei i)] in
                                                                                             
                   

theorem recovered_8
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x) :
    ∀ k : ℕ, F (x k) ≤ F (x 0) := by
  first
  | exact _root_.alternating_minimization_objective_le_initial
  | exact _root_.alternating_minimization_objective_le_initial (F := F) (x := x) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_objective_le_initial <;> assumption

#print axioms recovered_8
end

end

section

variable {p : ℕ} {Ei : Fin p → Type u}

section

variable [∀ i, PseudoMetricSpace (Ei i)]

                                                                                                
                                                                                        

theorem recovered_9
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory F x) :
    Bornology.IsBounded (Set.range x) := by
  first
  | exact _root_.alternating_minimization_trajectory_range_bounded
  | exact _root_.alternating_minimization_trajectory_range_bounded (F := F) (x := x) (hlevel := hlevel) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_trajectory_range_bounded <;> assumption

#print axioms recovered_9
section

variable [ProperSpace ((i : Fin p) → Ei i)]

omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                               
                                                                          

theorem recovered_10
    (x : ℕ → (i : Fin p) → Ei i) (k : ℕ) (i : Fin p) (yi : Ei i) :
    alternating_minimization_partial_state (x k) (x (k + 1)) i yi =
      Function.update (alternating_minimization_prefix_state x k i.1) i yi := by
  first
  | exact _root_.alternating_minimization_partial_state_eq_update_prefix_state
  | exact _root_.alternating_minimization_partial_state_eq_update_prefix_state (x := x) (k := k) (i := i) (yi := yi)
  | solve | apply _root_.alternating_minimization_partial_state_eq_update_prefix_state <;> assumption

#print axioms recovered_10
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                              
            

theorem recovered_11
    (x : ℕ → (i : Fin p) → Ei i) (k : ℕ) (i j : Fin p) (hji : j ≠ i) :
    alternating_minimization_prefix_state x k (i.1 + 1) j =
      alternating_minimization_prefix_state x k i.1 j := by
  first
  | exact _root_.alternating_minimization_prefix_state_succ_eq_of_ne
  | exact _root_.alternating_minimization_prefix_state_succ_eq_of_ne (x := x) (k := k) (i := i) (j := j) (hji := hji)
  | solve | apply _root_.alternating_minimization_prefix_state_succ_eq_of_ne <;> assumption

#print axioms recovered_11
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                             
                                        

theorem recovered_12
    (x : ℕ → (i : Fin p) → Ei i) (k n : ℕ) (hn : p ≤ n) :
    alternating_minimization_prefix_state x k n = x (k + 1) := by
  first
  | exact _root_.alternating_minimization_prefix_state_eq_next_iterate_of_ge
  | exact _root_.alternating_minimization_prefix_state_eq_next_iterate_of_ge (x := x) (k := k) (n := n) (hn := hn)
  | solve | apply _root_.alternating_minimization_prefix_state_eq_next_iterate_of_ge <;> assumption

#print axioms recovered_12
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                              
                                                                                                
             

theorem recovered_13
    (x : ℕ → (i : Fin p) → Ei i) (ψ : ℕ → ℕ) (i : Fin p)
    {xBar y : (j : Fin p) → Ei j}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    (hnext :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) (i.1 + 1)) atTop (𝓝 y)) :
    Inseparable y (Function.update xBar i (y i)) := by
  first
  | exact _root_.alternating_minimization_prefix_state_limit_inseparable_update
  | exact _root_.alternating_minimization_prefix_state_limit_inseparable_update (x := x) (ψ := ψ) (i := i) (xBar := xBar) (y := y) (hstage := hstage) (hnext := hnext)
  | solve | apply _root_.alternating_minimization_prefix_state_limit_inseparable_update <;> assumption

#print axioms recovered_13
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                            
                                                                         

theorem recovered_14
    (x : ℕ → (i : Fin p) → Ei i) (ψ : ℕ → ℕ) (i : Fin p)
    [T0Space ((j : Fin p) → Ei j)]
    {xBar y : (j : Fin p) → Ei j}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    (hnext :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) (i.1 + 1)) atTop (𝓝 y)) :
    y = Function.update xBar i (y i) := by
  first
  | exact _root_.alternating_minimization_prefix_state_limit_eq_update
  | exact _root_.alternating_minimization_prefix_state_limit_eq_update (x := x) (ψ := ψ) (i := i) (xBar := xBar) (y := y) (hstage := hstage) (hnext := hnext)
  | solve | apply _root_.alternating_minimization_prefix_state_limit_eq_update <;> assumption

#print axioms recovered_14

lemma recovered_15
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {z | F z ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory F x) :
    IsCompact {z | F z ≤ (((F (x 0)).toReal : ℝ) : EReal)} := by
  first
  | exact _root_.alternating_minimization_initial_sublevel_compact
  | exact _root_.alternating_minimization_initial_sublevel_compact (F := F) (x := x) (hclosed := hclosed) (hlevel := hlevel) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_initial_sublevel_compact <;> assumption

#print axioms recovered_15
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                  

lemma recovered_16
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    (k n : ℕ) (hn : n ≤ p) :
    alternating_minimization_prefix_state x k n ∈
      {z | F z ≤ (((F (x 0)).toReal : ℝ) : EReal)} := by
  first
  | exact _root_.alternating_minimization_prefix_state_mem_initial_sublevel
  | exact _root_.alternating_minimization_prefix_state_mem_initial_sublevel (F := F) (x := x) (htraj := htraj) (k := k) (n := n) (hn := hn)
  | solve | apply _root_.alternating_minimization_prefix_state_mem_initial_sublevel <;> assumption

#print axioms recovered_16
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                              
                                           

lemma recovered_17
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    (k : ℕ) (i : Fin p) :
    IsMinOn F
      {u |
        u ∈ {z | F z ≤ (((F (x 0)).toReal : ℝ) : EReal)} ∧
          u = Function.update (alternating_minimization_prefix_state x k i.1) i (u i)}
      (alternating_minimization_prefix_state x k (i.1 + 1)) := by
  first
  | exact _root_.alternating_minimization_step_isMinOn_initial_sublevel_fiber
  | exact _root_.alternating_minimization_step_isMinOn_initial_sublevel_fiber (F := F) (x := x) (htraj := htraj) (k := k) (i := i)
  | solve | apply _root_.alternating_minimization_step_isMinOn_initial_sublevel_fiber <;> assumption

#print axioms recovered_17
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                
                                                 

theorem recovered_18
    (F : ((i : Fin p) → Ei i) → EReal)
    (hcont : ContinuousOn F (effective_domain F))
    {u : ℕ → (i : Fin p) → Ei i} {xBar : (i : Fin p) → Ei i}
    (hxBar : xBar ∈ effective_domain F)
    (hu : Tendsto u atTop (𝓝 xBar))
    (hu_dom : ∀ n, u n ∈ effective_domain F) :
    Tendsto (fun n ↦ F (u n)) atTop (𝓝 (F xBar)) := by
  first
  | exact _root_.alternating_minimization_tendsto_objective_of_tendsto
  | exact _root_.alternating_minimization_tendsto_objective_of_tendsto (F := F) (hcont := hcont) (u := u) (xBar := xBar) (hxBar := hxBar) (hu := hu) (hu_dom := hu_dom)
  | solve | apply _root_.alternating_minimization_tendsto_objective_of_tendsto <;> assumption

#print axioms recovered_18
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                             
                          

theorem recovered_19
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    (k n : ℕ) (hn : n < p) :
    F (alternating_minimization_prefix_state x k (n + 1)) ≤
      F (alternating_minimization_prefix_state x k n) := by
  first
  | exact _root_.alternating_minimization_prefix_state_succ_objective_le
  | exact _root_.alternating_minimization_prefix_state_succ_objective_le (F := F) (x := x) (htraj := htraj) (k := k) (n := n) (hn := hn)
  | solve | apply _root_.alternating_minimization_prefix_state_succ_objective_le <;> assumption

#print axioms recovered_19
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                  
                            

theorem recovered_20
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    (k : ℕ) :
    Antitone fun n ↦ F (alternating_minimization_prefix_state x k n) := by
  first
  | exact _root_.alternating_minimization_prefix_state_objective_antitone
  | exact _root_.alternating_minimization_prefix_state_objective_antitone (F := F) (x := x) (htraj := htraj) (k := k)
  | solve | apply _root_.alternating_minimization_prefix_state_objective_antitone <;> assumption

#print axioms recovered_20
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                 
                   

theorem recovered_21
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    (k n : ℕ) :
    F (x (k + 1)) ≤ F (alternating_minimization_prefix_state x k n) := by
  first
  | exact _root_.alternating_minimization_next_iterate_objective_le_prefix_state
  | exact _root_.alternating_minimization_next_iterate_objective_le_prefix_state (F := F) (x := x) (htraj := htraj) (k := k) (n := n)
  | solve | apply _root_.alternating_minimization_next_iterate_objective_le_prefix_state <;> assumption

#print axioms recovered_21
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                 

theorem recovered_22
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x) :
    Antitone fun k ↦ F (x k) := by
  first
  | exact _root_.alternating_minimization_objective_antitone
  | exact _root_.alternating_minimization_objective_antitone (F := F) (x := x) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_objective_antitone <;> assumption

#print axioms recovered_22
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                
                                                         

theorem recovered_23
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {ℓ : EReal}
    (hFx :
      Tendsto (fun m ↦ F (x (ψ m))) atTop (𝓝 ℓ)) :
    Tendsto (fun m ↦ F (x (ψ m + 1))) atTop (𝓝 ℓ) := by
  first
  | exact _root_.alternating_minimization_shifted_objective_tendsto
  | exact _root_.alternating_minimization_shifted_objective_tendsto (F := F) (x := x) (htraj := htraj) (ψ := ψ) (hψ := hψ) (ℓ := ℓ) (hFx := hFx)
  | solve | apply _root_.alternating_minimization_shifted_objective_tendsto <;> assumption

#print axioms recovered_23
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                            
                                                           

theorem recovered_24
    (F : ((i : Fin p) → Ei i) → EReal) (hclosed : LowerSemicontinuous F)
    {u : ℕ → (i : Fin p) → Ei i} {xBar : (i : Fin p) → Ei i}
    (hu : Tendsto u atTop (𝓝 xBar)) :
    F xBar ≤ Filter.liminf (fun k ↦ F (u k)) atTop := by
  first
  | exact _root_.lowerSemicontinuousValue_le_liminfAlongSequence
  | exact _root_.lowerSemicontinuousValue_le_liminfAlongSequence (F := F) (hclosed := hclosed) (u := u) (xBar := xBar) (hu := hu)
  | solve | apply _root_.lowerSemicontinuousValue_le_liminfAlongSequence <;> assumption

#print axioms recovered_24
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                  
                                                                                                
                   

theorem recovered_25
    (F : ((i : Fin p) → Ei i) → EReal)
    (xBar y : (j : Fin p) → Ei j) (i : Fin p)
    (hyArgmin : y i ∈ alternating_minimization_argmin F xBar i)
    (hFy : F (Function.update xBar i (y i)) = F xBar) :
    xBar i ∈ alternating_minimization_argmin F xBar i := by
  first
  | exact _root_.alternating_minimization_base_coordinate_mem_argmin_of_limit
  | exact _root_.alternating_minimization_base_coordinate_mem_argmin_of_limit (F := F) (xBar := xBar) (y := y) (i := i) (hyArgmin := hyArgmin) (hFy := hFy)
  | solve | apply _root_.alternating_minimization_base_coordinate_mem_argmin_of_limit <;> assumption

#print axioms recovered_25
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                
                                                                                                 
                                                           

theorem recovered_26
    (F : ((i : Fin p) → Ei i) → EReal)
    (xBar y : (j : Fin p) → Ei j) (i : Fin p)
    (hxBar : xBar ∈ effective_domain F)
    (hyUpdate : Inseparable y (Function.update xBar i (y i)))
    (hyArgmin : y i ∈ alternating_minimization_argmin F xBar i)
    (hFy : F (Function.update xBar i (y i)) = F xBar)
    (hunique :
      ∀ xBar ∈ effective_domain F, ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin F xBar i)) :
    Inseparable y xBar := by
  first
  | exact _root_.alternating_minimization_limit_block_inseparable_cluster_point
  | exact _root_.alternating_minimization_limit_block_inseparable_cluster_point (F := F) (xBar := xBar) (y := y) (i := i) (hxBar := hxBar) (hyUpdate := hyUpdate) (hyArgmin := hyArgmin) (hFy := hFy) (hunique := hunique)
  | solve | apply _root_.alternating_minimization_limit_block_inseparable_cluster_point <;> assumption

#print axioms recovered_26
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                            
                                

theorem recovered_27
    (F : ((i : Fin p) → Ei i) → EReal)
    (xBar y : (j : Fin p) → Ei j) (i : Fin p)
    [T0Space ((j : Fin p) → Ei j)]
    (hxBar : xBar ∈ effective_domain F)
    (hyUpdate : Inseparable y (Function.update xBar i (y i)))
    (hyArgmin : y i ∈ alternating_minimization_argmin F xBar i)
    (hFy : F (Function.update xBar i (y i)) = F xBar)
    (hunique :
      ∀ xBar ∈ effective_domain F, ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin F xBar i)) :
    y = xBar := by
  first
  | exact _root_.alternating_minimization_limit_block_eq_cluster_point
  | exact _root_.alternating_minimization_limit_block_eq_cluster_point (F := F) (xBar := xBar) (y := y) (i := i) (hxBar := hxBar) (hyUpdate := hyUpdate) (hyArgmin := hyArgmin) (hFy := hFy) (hunique := hunique)
  | solve | apply _root_.alternating_minimization_limit_block_eq_cluster_point <;> assumption

#print axioms recovered_27
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                              
                                

lemma recovered_28
    (F : ((i : Fin p) → Ei i) → EReal)
    {xBar : (j : Fin p) → Ei j} (i : Fin p)
    (hxBar : xBar ∈ effective_domain F) {yi : Ei i}
    (hyArgmin : yi ∈ alternating_minimization_argmin F xBar i) :
    Function.update xBar i yi ∈ effective_domain F := by
  first
  | exact _root_.alternating_minimization_argmin_update_mem_effective_domain_of_base_mem
  | exact _root_.alternating_minimization_argmin_update_mem_effective_domain_of_base_mem (F := F) (xBar := xBar) (i := i) (hxBar := hxBar) (yi := yi) (hyArgmin := hyArgmin)
  | solve | apply _root_.alternating_minimization_argmin_update_mem_effective_domain_of_base_mem <;> assumption

#print axioms recovered_28
omit [∀ i, PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                 
                                                                       

lemma recovered_29
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory F x)
    {ψ : ℕ → ℕ} (i : Fin p) (zi : Ei i) :
    ∀ m,
      F (alternating_minimization_prefix_state x (ψ m) (i.1 + 1)) ≤
        F (Function.update (alternating_minimization_prefix_state x (ψ m) i.1) i zi) := by
  first
  | exact _root_.alternating_minimization_prefix_state_step_compare_with_fixed_competitor
  | exact _root_.alternating_minimization_prefix_state_step_compare_with_fixed_competitor (F := F) (x := x) (htraj := htraj) (ψ := ψ) (i := i) (zi := zi)
  | solve | apply _root_.alternating_minimization_prefix_state_step_compare_with_fixed_competitor <;> assumption

#print axioms recovered_29
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                       
                                              

lemma recovered_30
    (x : ℕ → (i : Fin p) → Ei i)
    {xBar : (j : Fin p) → Ei j} {ψ : ℕ → ℕ}
    (i : Fin p) (zi : Ei i)
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar)) :
    Tendsto
      (fun m ↦ Function.update (alternating_minimization_prefix_state x (ψ m) i.1) i zi)
      atTop
      (𝓝 (Function.update xBar i zi)) := by
  first
  | exact _root_.alternating_minimization_tendsto_fixed_block_competitor_update
  | exact _root_.alternating_minimization_tendsto_fixed_block_competitor_update (x := x) (xBar := xBar) (ψ := ψ) (i := i) (zi := zi) (hstage := hstage)
  | solve | apply _root_.alternating_minimization_tendsto_fixed_block_competitor_update <;> assumption

#print axioms recovered_30
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                              
                                                                                       
                               

lemma recovered_31
    (x : ℕ → (i : Fin p) → Ei i)
    {xBar : (j : Fin p) → Ei j} {ψ : ℕ → ℕ}
    (i : Fin p) {ziSeq : ℕ → Ei i} {zi : Ei i}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    (hzi :
      Tendsto ziSeq atTop (𝓝 zi)) :
    Tendsto
      (fun m ↦ Function.update (alternating_minimization_prefix_state x (ψ m) i.1) i (ziSeq m))
      atTop
      (𝓝 (Function.update xBar i zi)) := by
  first
  | exact _root_.alternating_minimization_tendsto_recovered_block_competitor_update
  | exact _root_.alternating_minimization_tendsto_recovered_block_competitor_update (x := x) (xBar := xBar) (ψ := ψ) (i := i) (ziSeq := ziSeq) (zi := zi) (hstage := hstage) (hzi := hzi)
  | solve | apply _root_.alternating_minimization_tendsto_recovered_block_competitor_update <;> assumption

#print axioms recovered_31
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                               
                                                            

lemma recovered_32
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hcont : ContinuousOn F (effective_domain F))
    {xBar : (j : Fin p) → Ei j} {ψ : ℕ → ℕ}
    (i : Fin p) {ziSeq : ℕ → Ei i} {zi : Ei i}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    (hz : Function.update xBar i zi ∈ effective_domain F)
    (hzi :
      Tendsto ziSeq atTop (𝓝 zi))
    (hzi_dom :
      ∀ m,
        Function.update (alternating_minimization_prefix_state x (ψ m) i.1) i (ziSeq m) ∈
          effective_domain F) :
    Tendsto
      (fun m ↦ F (Function.update (alternating_minimization_prefix_state x (ψ m) i.1) i
        (ziSeq m)))
      atTop
      (𝓝 (F (Function.update xBar i zi))) := by
  first
  | exact _root_.alternating_minimization_recovered_competitor_objective_tendsto
  | exact _root_.alternating_minimization_recovered_competitor_objective_tendsto (F := F) (x := x) (hcont := hcont) (xBar := xBar) (ψ := ψ) (i := i) (ziSeq := ziSeq) (zi := zi) (hstage := hstage) (hz := hz) (hzi := hzi) (hzi_dom := hzi_dom)
  | solve | apply _root_.alternating_minimization_recovered_competitor_objective_tendsto <;> assumption

#print axioms recovered_32
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                               
                                  

lemma recovered_33
    (x : ℕ → (i : Fin p) → Ei i)
    {y : (j : Fin p) → Ei j} {ψ : ℕ → ℕ}
    (i : Fin p)
    (hnext :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) (i.1 + 1)) atTop (𝓝 y)) :
    Tendsto (fun m ↦ x (ψ m + 1) i) atTop (𝓝 (y i)) := by
  first
  | exact _root_.alternating_minimization_stage_succ_coordinate_tendsto
  | exact _root_.alternating_minimization_stage_succ_coordinate_tendsto (x := x) (y := y) (ψ := ψ) (i := i) (hnext := hnext)
  | solve | apply _root_.alternating_minimization_stage_succ_coordinate_tendsto <;> assumption

#print axioms recovered_33
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                           
                                                         

lemma recovered_34
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (hcont : ContinuousOn F (effective_domain F))
    (htraj : is_alternating_minimization_trajectory F x)
    (xBar y : (j : Fin p) → Ei j) (i : Fin p)
    {ψ : ℕ → ℕ}
    (hxBar : xBar ∈ effective_domain F)
    (hyUpdate : Inseparable y (Function.update xBar i (y i)))
    (hnext :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) (i.1 + 1)) atTop (𝓝 y))
    (hFnext :
      Tendsto (fun m ↦ F (alternating_minimization_prefix_state x (ψ m) (i.1 + 1)))
        atTop (𝓝 (F xBar))) :
    Function.update xBar i (y i) ∈ effective_domain F ∧
      F (Function.update xBar i (y i)) = F xBar := by
  first
  | exact _root_.alternating_minimization_limit_block_updated_value_eq_cluster_value
  | exact _root_.alternating_minimization_limit_block_updated_value_eq_cluster_value (F := F) (x := x) (hclosed := hclosed) (hcont := hcont) (htraj := htraj) (xBar := xBar) (y := y) (i := i) (ψ := ψ) (hxBar := hxBar) (hyUpdate := hyUpdate) (hnext := hnext) (hFnext := hFnext)
  | solve | apply _root_.alternating_minimization_limit_block_updated_value_eq_cluster_value <;> assumption

#print axioms recovered_34
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                                
                                                                          

lemma recovered_35
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hcont : ContinuousOn F (effective_domain F))
    (htraj : is_alternating_minimization_trajectory F x)
    (xBar y : (j : Fin p) → Ei j) (i : Fin p)
    {ψ : ℕ → ℕ}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    (hFnext :
      Tendsto (fun m ↦ F (alternating_minimization_prefix_state x (ψ m) (i.1 + 1)))
        atTop (𝓝 (F xBar)))
    (hupdated_value :
      F (Function.update xBar i (y i)) = F xBar)
    {zi : Ei i} {ziSeq : ℕ → Ei i}
    (hz : Function.update xBar i zi ∈ effective_domain F)
    (hzi :
      Tendsto ziSeq atTop (𝓝 zi))
    (hzi_dom :
      ∀ m,
        Function.update (alternating_minimization_prefix_state x (ψ m) i.1) i (ziSeq m) ∈
          effective_domain F) :
    F (Function.update xBar i (y i)) ≤ F (Function.update xBar i zi) := by
  first
  | exact _root_.alternating_minimization_limit_block_compare_with_recovered_competitor
  | exact _root_.alternating_minimization_limit_block_compare_with_recovered_competitor (F := F) (x := x) (hcont := hcont) (htraj := htraj) (xBar := xBar) (y := y) (i := i) (ψ := ψ) (hstage := hstage) (hFnext := hFnext) (hupdated_value := hupdated_value) (zi := zi) (ziSeq := ziSeq) (hz := hz) (hzi := hzi) (hzi_dom := hzi_dom)
  | solve | apply _root_.alternating_minimization_limit_block_compare_with_recovered_competitor <;> assumption

#print axioms recovered_35
namespace AlternatingMinimization

namespace PrefixState

                                                                                              
                                                                                         

lemma recovered_36
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory F x)
    {ψ : ℕ → ℕ} {n : ℕ} (hn : n < p) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y : (i : Fin p) → Ei i,
        Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ (φ m)) (n + 1))
          atTop (𝓝 y) := by
  first
  | exact _root_.AlternatingMinimization.PrefixState.stage_succ_has_convergent_refinement
  | exact _root_.AlternatingMinimization.PrefixState.stage_succ_has_convergent_refinement (F := F) (x := x) (hclosed := hclosed) (hlevel := hlevel) (htraj := htraj) (ψ := ψ) (n := n) (hn := hn)
  | solve | apply _root_.AlternatingMinimization.PrefixState.stage_succ_has_convergent_refinement <;> assumption

#print axioms AlternatingMinimization.PrefixState.recovered_36
end PrefixState

end AlternatingMinimization

                                                                                              
                                                                              

lemma recovered_37
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (htraj : is_alternating_minimization_trajectory F x)
    (i : Fin p) {ψ : ℕ → ℕ} :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y : (j : Fin p) → Ei j,
        Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ (φ m)) (i.1 + 1))
          atTop (𝓝 y) ∧
        Tendsto (fun m ↦ x (ψ (φ m) + 1) i) atTop (𝓝 (y i)) ∧
        ∀ m,
          Function.update (alternating_minimization_prefix_state x (ψ (φ m)) i.1) i
            (x (ψ (φ m) + 1) i) ∈ effective_domain F := by
  first
  | exact _root_.alternating_minimization_stage_succ_refinement_as_recovered_updates
  | exact _root_.alternating_minimization_stage_succ_refinement_as_recovered_updates (F := F) (x := x) (hclosed := hclosed) (hlevel := hlevel) (htraj := htraj) (i := i) (ψ := ψ)
  | solve | apply _root_.alternating_minimization_stage_succ_refinement_as_recovered_updates <;> assumption

#print axioms recovered_37
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                              
                                                                 

lemma recovered_38
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (htraj : is_alternating_minimization_trajectory F x)
    {u : (j : Fin p) → Ei j} {ψ : ℕ → ℕ}
    (n : ℕ) (hn : n ≤ p)
    (hu :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) n) atTop (𝓝 u)) :
    u ∈ {z | F z ≤ (((F (x 0)).toReal : ℝ) : EReal)} := by
  first
  | exact _root_.alternating_minimization_prefix_state_limit_mem_initial_sublevel
  | exact _root_.alternating_minimization_prefix_state_limit_mem_initial_sublevel (F := F) (x := x) (hclosed := hclosed) (htraj := htraj) (u := u) (ψ := ψ) (n := n) (hn := hn) (hu := hu)
  | solve | apply _root_.alternating_minimization_prefix_state_limit_mem_initial_sublevel <;> assumption

#print axioms recovered_38
namespace AlternatingMinimization

namespace ChosenArgminUpdate

omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                         
                                         

lemma recovered_39
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (htraj : is_alternating_minimization_trajectory F x)
    {xBar : (j : Fin p) → Ei j} (i : Fin p)
    {ψ : ℕ → ℕ}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    {ziStar : Ei i}
    (hziStar : ziStar ∈ alternating_minimization_argmin F xBar i) :
    Function.update xBar i ziStar ∈ {z | F z ≤ (((F (x 0)).toReal : ℝ) : EReal)} := by
  first
  | exact _root_.AlternatingMinimization.ChosenArgminUpdate.mem_initial_sublevel
  | exact _root_.AlternatingMinimization.ChosenArgminUpdate.mem_initial_sublevel (F := F) (x := x) (hclosed := hclosed) (htraj := htraj) (xBar := xBar) (i := i) (ψ := ψ) (hstage := hstage) (ziStar := ziStar) (hziStar := hziStar)
  | solve | apply _root_.AlternatingMinimization.ChosenArgminUpdate.mem_initial_sublevel <;> assumption

#print axioms AlternatingMinimization.ChosenArgminUpdate.recovered_39
omit [ProperSpace ((i : Fin p) → Ei i)] in
                                                                                             
                                                                            

lemma recovered_40
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (htraj : is_alternating_minimization_trajectory F x)
    {xBar : (j : Fin p) → Ei j} (i : Fin p)
    {ψ : ℕ → ℕ}
    (hstage :
      Tendsto (fun m ↦ alternating_minimization_prefix_state x (ψ m) i.1) atTop (𝓝 xBar))
    (hxBar : xBar ∈ effective_domain F)
    {ziStar : Ei i}
    (hziStar : ziStar ∈ alternating_minimization_argmin F xBar i) :
    Function.update xBar i ziStar ∈ effective_domain F ∧
      Function.update xBar i ziStar ∈ {z | F z ≤ (((F (x 0)).toReal : ℝ) : EReal)} := by
  first
  | exact _root_.AlternatingMinimization.ChosenArgminUpdate.mem_effective_domain_and_mem_initial_sublevel
  | exact _root_.AlternatingMinimization.ChosenArgminUpdate.mem_effective_domain_and_mem_initial_sublevel (F := F) (x := x) (hclosed := hclosed) (htraj := htraj) (xBar := xBar) (i := i) (ψ := ψ) (hstage := hstage) (hxBar := hxBar) (ziStar := ziStar) (hziStar := hziStar)
  | solve | apply _root_.AlternatingMinimization.ChosenArgminUpdate.mem_effective_domain_and_mem_initial_sublevel <;> assumption

#print axioms AlternatingMinimization.ChosenArgminUpdate.recovered_40
end ChosenArgminUpdate

end AlternatingMinimization

end

end

end



end Recovery_F_9804d3caf46be605484858b5
