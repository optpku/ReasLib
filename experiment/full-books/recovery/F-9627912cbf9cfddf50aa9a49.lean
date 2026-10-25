import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.FiniteDomain
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Analysis.Convex.SubdifferentialSum
import ReasLib.Analysis.Convex.Sublinear
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9627912cbf9cfddf50aa9a49









                                                                               

open Filter
open scoped Pointwise Topology

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

                                                       
                                                                     
                                                                                              
                                                                                                  
  
recall subdifferential
recall effective_domain
recall is_convex_function

                                                       
                                                                                        
                                            
                                                                                            
                                                                                           
                                                                                            
                                                          
                                                                                            
                                                     

theorem recovered_0
    (f₁ f₂ : E → EReal) (x : E) :
    ∂ f₁(x) + ∂ f₂(x) ⊆ ∂ (f₁ + f₂)(x) := by
  first
  | exact _root_.sum_subdifferential_subset_subdifferential_add
  | exact _root_.sum_subdifferential_subset_subdifferential_add (f₁ := f₁) (f₂ := f₂) (x := x)
  | solve | apply _root_.sum_subdifferential_subset_subdifferential_add <;> assumption
  | solve | symm; apply _root_.sum_subdifferential_subset_subdifferential_add <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f₁ f₂ : E → EReal) (x : E)
    (h_ne_bot₁ : ∀ y, f₁ y ≠ ⊥)
    (h_ne_bot₂ : ∀ y, f₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ effective_domain f₁)
    (hx₂ : x ∈ effective_domain f₂) :
    ∂ f₁(x) + ∂ f₂(x) ⊆ ∂ (f₁ + f₂)(x) := by
  first
  | exact _root_.sum_subdifferential_subset_subdifferential_add_of_convex_effectiveDomain
  | exact _root_.sum_subdifferential_subset_subdifferential_add_of_convex_effectiveDomain (f₁ := f₁) (f₂ := f₂) (x := x) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.sum_subdifferential_subset_subdifferential_add_of_convex_effectiveDomain <;> assumption
  | solve | symm; apply _root_.sum_subdifferential_subset_subdifferential_add_of_convex_effectiveDomain <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                 
                                                                                       
                                                                         
                                       
recall finite_domain
recall effective_domain
recall is_convex_function
recall IsProperExtendedRealFunction
recall properExtendedRealFunctionOfConvexInteriorFiniteDomain
recall directionalDerivative_eq_coe_toReal_at_interior_point
recall directionalDerivativeToRealSublinear
recall dominatedLinearFunctional_memSubdifferential
recall subgradient_pairing_le_directional_derivative_at_interior_point
recall exists_real_has_directional_derivative_at_of_convex_interior_point
recall eventuallyMemFiniteDomainAlong
recall tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt

                                                                                       
                                                                                          

                                                                                            
                                                        

lemma recovered_2
    {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    x ∈ interior (finite_domain (f₁ + f₂)) := by
  first
  | exact _root_.memInterior_finiteDomain_add_of_memInteriors
  | exact _root_.memInterior_finiteDomain_add_of_memInteriors (f₁ := f₁) (f₂ := f₂) (x := x) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.memInterior_finiteDomain_add_of_memInteriors <;> assumption
  | solve | symm; apply _root_.memInterior_finiteDomain_add_of_memInteriors <;> assumption

#print axioms recovered_2

lemma recovered_3
    {f₁ f₂ : E → EReal} {x d : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    (directional_derivative (f₁ + f₂) x d).toReal ≤
      (directional_derivative f₁ x d).toReal + (directional_derivative f₂ x d).toReal := by
  first
  | exact _root_.directionalDerivativeToReal_add_le_of_memInteriors
  | exact _root_.directionalDerivativeToReal_add_le_of_memInteriors (f₁ := f₁) (f₂ := f₂) (x := x) (d := d) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.directionalDerivativeToReal_add_le_of_memInteriors <;> assumption
  | solve | symm; apply _root_.directionalDerivativeToReal_add_le_of_memInteriors <;> assumption

#print axioms recovered_3

lemma recovered_4
    {p₁ p₂ : E → ℝ} {g : Module.Dual ℝ E}
    (hp₁_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₁ (a • v) = a * p₁ v)
    (hp₁_add : ∀ u v : E, p₁ (u + v) ≤ p₁ u + p₁ v)
    (hp₂_hom : ∀ a : ℝ, 0 < a → ∀ v : E, p₂ (a • v) = a * p₂ v)
    (hp₂_add : ∀ u v : E, p₂ (u + v) ≤ p₂ u + p₂ v)
    (hg : ∀ d : E, g d ≤ p₁ d + p₂ d) :
    ∃ g₁ g₂ : Module.Dual ℝ E,
      g = g₁ + g₂ ∧
        (∀ d : E, g₁ d ≤ p₁ d) ∧
        ∀ d : E, g₂ d ≤ p₂ d := by
  first
  | exact _root_.exists_linearSplit_le_sublinearSum
  | exact _root_.exists_linearSplit_le_sublinearSum (p₁ := p₁) (p₂ := p₂) (g := g) (hp₁_hom := hp₁_hom) (hp₁_add := hp₁_add) (hp₂_hom := hp₂_hom) (hp₂_add := hp₂_add) (hg := hg)
  | solve | apply _root_.exists_linearSplit_le_sublinearSum <;> assumption
  | solve | symm; apply _root_.exists_linearSplit_le_sublinearSum <;> assumption

#print axioms recovered_4
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                            
                                                                            

lemma recovered_5
    {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂))
    {g : Module.Dual ℝ E}
    (hg : g ∈ ∂(f₁ + f₂)(x)) :
    g ∈ ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact _root_.mem_sum_subdifferential_of_mem_subdifferential_add
  | exact _root_.mem_sum_subdifferential_of_mem_subdifferential_add (f₁ := f₁) (f₂ := f₂) (x := x) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂) (g := g) (hg := hg)
  | solve | apply _root_.mem_sum_subdifferential_of_mem_subdifferential_add <;> assumption
  | solve | symm; apply _root_.mem_sum_subdifferential_of_mem_subdifferential_add <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f₁ f₂ : E → EReal) (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact _root_.subdifferential_add_eq_sum_subdifferential_of_mem_interiors
  | exact _root_.subdifferential_add_eq_sum_subdifferential_of_mem_interiors (f₁ := f₁) (f₂ := f₂) (x := x) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.subdifferential_add_eq_sum_subdifferential_of_mem_interiors <;> assumption
  | solve | symm; apply _root_.subdifferential_add_eq_sum_subdifferential_of_mem_interiors <;> assumption

#print axioms recovered_6

theorem recovered_7
    (f₁ f₂ : E → EReal) [IsProperExtendedRealFunction f₁] [IsProperExtendedRealFunction f₂] (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (effective_domain f₁))
    (hx₂ : x ∈ interior (effective_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact _root_.subdifferential_add_eq_sum_subdifferential_of_proper_convex
  | exact _root_.subdifferential_add_eq_sum_subdifferential_of_proper_convex (f₁ := f₁) (f₂ := f₂) (x := x) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.subdifferential_add_eq_sum_subdifferential_of_proper_convex <;> assumption
  | solve | symm; apply _root_.subdifferential_add_eq_sum_subdifferential_of_proper_convex <;> assumption

#print axioms recovered_7
end



end Recovery_F_9627912cbf9cfddf50aa9a49
