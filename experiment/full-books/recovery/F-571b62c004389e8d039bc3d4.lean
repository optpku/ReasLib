import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_22
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_21
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_571b62c004389e8d039bc3d4








                                                                               

universe u v

open scoped Topology

section

  
                                                                                                 
                                                           

                                                            
                                                                                                
                                               
                                                                                   
                                                                                   
                   
                                                                                                 
                                                                        

                                                                                             
                                                                                                 
                                                                                              
                                                                                            
                                                                                                
                                                                                              
            
  
variable {E : Type u} {ι : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Finite ι] [Nonempty ι]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                              
                                     

lemma recovered_0
    (f : ι → E → EReal)
    (h_ne_bot : ∀ i : ι, ∀ y : E, f i y ≠ ⊥) :
    ∀ y : E, (⨆ i : ι, f i y) ≠ ⊥ := by
  first
  | exact _root_.pointwiseSup_ne_bot
  | exact _root_.pointwiseSup_ne_bot (f := f) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.pointwiseSup_ne_bot <;> assumption
  | solve | symm; apply _root_.pointwiseSup_ne_bot <;> assumption

#print axioms recovered_0
alias «pointwiseSup_ne_bot» := recovered_0
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                          
                                                                           

lemma recovered_1
    (f : ι → E → EReal) (x : E)
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i))) :
    x ∈ interior (effective_domain fun y ↦ ⨆ i : ι, f i y) := by
  first
  | exact _root_.pointwiseSup_memInterior_effectiveDomain
  | exact _root_.pointwiseSup_memInterior_effectiveDomain (f := f) (x := x) (hx := hx)
  | solve | apply _root_.pointwiseSup_memInterior_effectiveDomain <;> assumption
  | solve | symm; apply _root_.pointwiseSup_memInterior_effectiveDomain <;> assumption

#print axioms recovered_1
alias «pointwiseSup_memInterior_effectiveDomain» := recovered_1

lemma recovered_2
    (S : Set (Module.Dual ℝ E)) (d : E) :
    support_function
        ((LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) '' S)
        (ContinuousLinearMap.apply ℝ ℝ d) =
      support_function S (Module.Dual.eval ℝ E d) := by
  first
  | exact _root_.supportFunction_image_toContinuousLinearMap_eval
  | exact _root_.supportFunction_image_toContinuousLinearMap_eval (S := S) (d := d)
  | solve | apply _root_.supportFunction_image_toContinuousLinearMap_eval <;> assumption
  | solve | symm; apply _root_.supportFunction_image_toContinuousLinearMap_eval <;> assumption

#print axioms recovered_2
alias «supportFunction_image_toContinuousLinearMap_eval» := recovered_2

lemma recovered_3
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {κ : Type*} (A : κ → Set V) (l : Module.Dual ℝ V) :
    support_function (⋃ i : κ, A i) l = ⨆ i : κ, support_function (A i) l := by
  first
  | exact _root_.supportFunction_iUnion_apply
  | exact _root_.supportFunction_iUnion_apply (V := V) (κ := κ) (A := A) (l := l)
  | solve | apply _root_.supportFunction_iUnion_apply <;> assumption
  | solve | symm; apply _root_.supportFunction_iUnion_apply <;> assumption

#print axioms recovered_3
alias «supportFunction_iUnion_apply» := recovered_3

lemma recovered_4
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : Set V) (l : Module.Dual ℝ V) :
    support_function (convexHull ℝ A) l = support_function A l := by
  first
  | exact _root_.supportFunction_convexHull_apply
  | exact _root_.supportFunction_convexHull_apply (V := V) (A := A) (l := l)
  | solve | apply _root_.supportFunction_convexHull_apply <;> assumption
  | solve | symm; apply _root_.supportFunction_convexHull_apply <;> assumption

#print axioms recovered_4
alias «supportFunction_convexHull_apply» := recovered_4

lemma recovered_5
    (f : E → EReal) (x : E)
    (h_ne_bot : ∀ y : E, f y ≠ ⊥)
    (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    IsCompact (∂ₛ f(x)) := by
  first
  | exact _root_.isCompact_strongDualSubdifferential_at_interior_point
  | exact _root_.isCompact_strongDualSubdifferential_at_interior_point (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.isCompact_strongDualSubdifferential_at_interior_point <;> assumption
  | solve | symm; apply _root_.isCompact_strongDualSubdifferential_at_interior_point <;> assumption

#print axioms recovered_5
alias «isCompact_strongDualSubdifferential_at_interior_point» := recovered_5
omit [Nonempty ι] in
                                                                                                 
           

lemma recovered_6
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i : ι, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i : ι, is_convex_function (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i))) :
    IsCompact
      (convexHull ℝ
        (⋃ i : {i : ι // f i x = ⨆ j : ι, f j x}, ∂ₛ (f i.1)(x))) := by
  first
  | exact _root_.isCompact_convexHull_iUnion_active_strongDualSubdifferential
  | exact _root_.isCompact_convexHull_iUnion_active_strongDualSubdifferential (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.isCompact_convexHull_iUnion_active_strongDualSubdifferential <;> assumption
  | solve | symm; apply _root_.isCompact_convexHull_iUnion_active_strongDualSubdifferential <;> assumption

#print axioms recovered_6
alias «isCompact_convexHull_iUnion_active_strongDualSubdifferential» := recovered_6

theorem recovered_7
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i : ι, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i : ι, is_convex_function (f i))
    (hx : x ∈ ⋂ i : ι, interior (effective_domain (f i))) :
    ∂ (fun y ↦ ⨆ i : ι, f i y)(x) =
      convexHull ℝ (⋃ i : {i : ι // f i x = ⨆ j : ι, f j x}, ∂ (f i)(x)) := by
  first
  | exact _root_.subdifferential.iSup_eq_convexHull_active
  | exact _root_.subdifferential.iSup_eq_convexHull_active (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential.iSup_eq_convexHull_active <;> assumption
  | solve | symm; apply _root_.subdifferential.iSup_eq_convexHull_active <;> assumption

#print axioms recovered_7
alias «subdifferential_pointwise_max_eq_convexHull_iUnion_active_subdifferential» := recovered_7
end



end Recovery_F_571b62c004389e8d039bc3d4
