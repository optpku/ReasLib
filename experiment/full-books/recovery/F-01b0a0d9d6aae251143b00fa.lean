import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Remark_8_8
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_01b0a0d9d6aae251143b00fa





                                                                               

universe u

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                                                               
                                                                                          
                                                                                             
                                                                                
                                

theorem recovered_0
    (f : E → EReal) (C : Set E) (hf_convex : is_convex_function f)
    (hC : C ⊆ interior (effective_domain f)) :
    C ⊆ subdifferential_domain f := by
  first
  | exact _root_.subset_subdifferential_domain_of_subset_interior_effective_domain
  | exact _root_.subset_subdifferential_domain_of_subset_interior_effective_domain (f := f) (C := C) (hf_convex := hf_convex) (hC := hC)
  | solve | apply _root_.subset_subdifferential_domain_of_subset_interior_effective_domain <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (C : Set E) (fOpt : ℝ)
    (hC_closed : IsClosed C) (hf_closed : LowerSemicontinuous f) :
    IsClosed (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) := by
  first
  | exact _root_.isClosed_inter_real_sublevelSet
  | exact _root_.isClosed_inter_real_sublevelSet (f := f) (C := C) (fOpt := fOpt) (hC_closed := hC_closed) (hf_closed := hf_closed)
  | solve | apply _root_.isClosed_inter_real_sublevelSet <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (C : Set E) (fOpt : ℝ)
    (hC_closed : IsClosed C) (hf_closed : LowerSemicontinuous f)
    (hX_nonempty : (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)).Nonempty)
    {x : E} (hx : x ∉ C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) :
    0 < Metric.infDist x (C ∩ f ⁻¹' Set.Iic (fOpt : EReal)) := by
  first
  | exact _root_.infDist_pos_of_not_mem_inter_real_sublevelSet
  | exact _root_.infDist_pos_of_not_mem_inter_real_sublevelSet (f := f) (C := C) (fOpt := fOpt) (hC_closed := hC_closed) (hf_closed := hf_closed) (hX_nonempty := hX_nonempty) (x := x) (hx := hx)
  | solve | apply _root_.infDist_pos_of_not_mem_inter_real_sublevelSet <;> assumption

#print axioms recovered_2
end



end Recovery_F_01b0a0d9d6aae251143b00fa
