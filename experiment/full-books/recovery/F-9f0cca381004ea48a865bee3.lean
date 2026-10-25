import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_13
import ReasLib.Analysis.MetricSpace.MaxDistance
import ReasLib.Set.Lattice
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9f0cca381004ea48a865bee3



                                                                               

universe u v

noncomputable section

section

variable {ι : Type v} {α : Type u} [Fintype ι] [Nonempty ι] [PseudoMetricSpace α]

                                                                                              
                                                                                             
                                                                                                  
                                                                                                  
                                                                                             
                             

                                                                                        
                                                            
                          

def recovered_0 (S : ι → Set α) : α → ℝ :=
  fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i))

                                                                                           
                                                                       
                                                                                                   
                                        

example : @recovered_0 = @_root_.convex_feasibility_max_distance := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (S : ι → Set α) (x : α) :
    convex_feasibility_max_distance S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  first
  | exact _root_.convex_feasibility_max_distance_apply
  | exact _root_.convex_feasibility_max_distance_apply (S := S) (x := x)
  | solve | apply _root_.convex_feasibility_max_distance_apply <;> assumption

#print axioms recovered_1
omit [Fintype ι] [Nonempty ι] [PseudoMetricSpace α] in
                                                                                                   
              

theorem recovered_2 {S : ι → Set α} (hinter : (⋂ i, S i).Nonempty) :
    ∀ i, (S i).Nonempty := by
  first
  | exact _root_.set_nonempty_of_nonempty_iInter
  | exact _root_.set_nonempty_of_nonempty_iInter (S := S) (hinter := hinter)
  | solve | apply _root_.set_nonempty_of_nonempty_iInter <;> assumption

#print axioms recovered_2

theorem recovered_3 (S : ι → Set α) (x : α) :
    0 ≤ convex_feasibility_max_distance S x := by
  first
  | exact _root_.convex_feasibility_max_distance_nonneg
  | exact _root_.convex_feasibility_max_distance_nonneg (S := S) (x := x)
  | solve | apply _root_.convex_feasibility_max_distance_nonneg <;> assumption

#print axioms recovered_3

theorem recovered_4
    (S : ι → Set α) {x : α} (hx : x ∈ ⋂ i, S i) :
    convex_feasibility_max_distance S x = 0 := by
  first
  | exact _root_.convex_feasibility_max_distance_eq_zero_of_mem_iInter
  | exact _root_.convex_feasibility_max_distance_eq_zero_of_mem_iInter (S := S) (x := x) (hx := hx)
  | solve | apply _root_.convex_feasibility_max_distance_eq_zero_of_mem_iInter <;> assumption

#print axioms recovered_4

theorem recovered_5
    {S : ι → Set α} (hclosed : ∀ i, IsClosed (S i)) (hinter : (⋂ i, S i).Nonempty) {x : α}
    (hx0 : convex_feasibility_max_distance S x = 0) :
    x ∈ ⋂ i, S i := by
  first
  | exact _root_.mem_iInter_of_convex_feasibility_max_distance_eq_zero
  | exact _root_.mem_iInter_of_convex_feasibility_max_distance_eq_zero (S := S) (hclosed := hclosed) (hinter := hinter) (x := x) (hx0 := hx0)
  | solve | apply _root_.mem_iInter_of_convex_feasibility_max_distance_eq_zero <;> assumption

#print axioms recovered_5

theorem recovered_6
    {S : ι → Set α} (hclosed : ∀ i, IsClosed (S i)) (hinter : (⋂ i, S i).Nonempty) {x : α} :
    IsMinOn (convex_feasibility_max_distance S) Set.univ x ↔ x ∈ ⋂ i, S i := by
  first
  | exact _root_.isMinOn_convex_feasibility_max_distance_iff_mem_iInter
  | exact _root_.isMinOn_convex_feasibility_max_distance_iff_mem_iInter (S := S) (hclosed := hclosed) (hinter := hinter) (x := x)
  | solve | apply _root_.isMinOn_convex_feasibility_max_distance_iff_mem_iInter <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_9f0cca381004ea48a865bee3
