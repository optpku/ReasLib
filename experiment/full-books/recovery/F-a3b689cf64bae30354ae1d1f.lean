import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.InnerProductSpace.MetricProjection
import ReasLib.Analysis.Normed.Projection
import ReasLib.Analysis.Optimization.Proximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a3b689cf64bae30354ae1d1f





                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                                
                                                                                           
                                                                                         
                                                                                               
                                                                                               
                                       

                                                                                     
                          

def recovered_0 (C : Set E) : E → Set E :=
  fun x ↦ {y | y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y}


example : @recovered_0 = (by first | exact @_root_.projection_mapping | (apply _root_.projection_mapping <;> assumption) | (intros; apply _root_.projection_mapping <;> assumption)) := rfl
#print axioms recovered_0

                                                                                          
                                                                                  
                                                                                               
            
@[simp]

theorem recovered_1 {C : Set E} {x y : E} :
    y ∈ P[C] x ↔ y ∈ C ∧ IsMinOn (fun z ↦ ‖z - x‖) C y := by
  first
  | exact _root_.mem_projection_mapping_iff
  | exact _root_.mem_projection_mapping_iff (C := C) (x := x) (y := y)
  | solve | apply _root_.mem_projection_mapping_iff <;> assumption
  | solve | symm; apply _root_.mem_projection_mapping_iff <;> assumption

#print axioms recovered_1

theorem recovered_2 {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    y ∈ C := by
  first
  | exact _root_.mem_of_mem_projection_mapping
  | exact _root_.mem_of_mem_projection_mapping (C := C) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.mem_of_mem_projection_mapping <;> assumption
  | solve | symm; apply _root_.mem_of_mem_projection_mapping <;> assumption

#print axioms recovered_2

theorem recovered_3 {C : Set E} {x y : E} (hy : y ∈ P[C] x) :
    ‖x - y‖ = ⨅ z : C, ‖x - z‖ := by
  first
  | exact _root_.norm_eq_iInf_of_mem_projection_mapping
  | exact _root_.norm_eq_iInf_of_mem_projection_mapping (C := C) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.norm_eq_iInf_of_mem_projection_mapping <;> assumption
  | solve | symm; apply _root_.norm_eq_iInf_of_mem_projection_mapping <;> assumption

#print axioms recovered_3

theorem recovered_4
    (C D : Set E) (x : E)
    (hproj_nonempty : (P[C] x).Nonempty)
    (hproj_subset : P[C] x ⊆ D) :
    P[D ∩ C] x = P[C] x := by
  first
  | exact _root_.projection_mapping_inter_eq_of_projection_mapping_subset
  | exact _root_.projection_mapping_inter_eq_of_projection_mapping_subset (C := C) (D := D) (x := x) (hproj_nonempty := hproj_nonempty) (hproj_subset := hproj_subset)
  | solve | apply _root_.projection_mapping_inter_eq_of_projection_mapping_subset <;> assumption
  | solve | symm; apply _root_.projection_mapping_inter_eq_of_projection_mapping_subset <;> assumption

#print axioms recovered_4

theorem recovered_5 [ProperSpace E]
    (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (x : E) :
    (P[C] x).Nonempty := by
  first
  | exact _root_.projection_mapping_nonempty_of_nonempty_isClosed
  | exact _root_.projection_mapping_nonempty_of_nonempty_isClosed (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (x := x)
  | solve | apply _root_.projection_mapping_nonempty_of_nonempty_isClosed <;> assumption
  | solve | symm; apply _root_.projection_mapping_nonempty_of_nonempty_isClosed <;> assumption

#print axioms recovered_5
section InnerProduct

variable [InnerProductSpace ℝ E]

                                                                                                 
                                                                                               
                                                                                                   
                                                                                    
                                                                                    

theorem recovered_6 {C : Set E} (hC_convex : Convex ℝ C) {x u v : E}
    (hu : u ∈ P[C] x) (hv : v ∈ P[C] x) : u = v := by
  first
  | exact _root_.eq_of_mem_projection_mapping
  | exact _root_.eq_of_mem_projection_mapping (C := C) (hC_convex := hC_convex) (x := x) (u := u) (v := v) (hu := hu) (hv := hv)
  | solve | apply _root_.eq_of_mem_projection_mapping <;> assumption
  | solve | symm; apply _root_.eq_of_mem_projection_mapping <;> assumption

#print axioms recovered_6

theorem recovered_7
    (C : Set E) (hC_convex : Convex ℝ C) (x : E) :
    (P[C] x).Subsingleton := by
  first
  | exact _root_.projection_mapping_subsingleton
  | exact _root_.projection_mapping_subsingleton (C := C) (hC_convex := hC_convex) (x := x)
  | solve | apply _root_.projection_mapping_subsingleton <;> assumption
  | solve | symm; apply _root_.projection_mapping_subsingleton <;> assumption

#print axioms recovered_7
end InnerProduct

                                                                                          
                                                                                         
                                                                                                 
                                                                                               
                          
                                                                                              
                                                          

theorem recovered_8 (C : Set E) (hC : C.Nonempty) (x : E) :
    prox[extendedIndicator C] x = P[C] x := by
  first
  | exact _root_.prox_extendedIndicator_eq_projection_mapping
  | exact _root_.prox_extendedIndicator_eq_projection_mapping (C := C) (hC := hC) (x := x)
  | solve | apply _root_.prox_extendedIndicator_eq_projection_mapping <;> assumption
  | solve | symm; apply _root_.prox_extendedIndicator_eq_projection_mapping <;> assumption

#print axioms recovered_8
end



end Recovery_F_a3b689cf64bae30354ae1d1f
