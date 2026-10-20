import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_16
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.FiniteDomain
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Analysis.Convex.SubdifferentialSum
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b19c7729efc9402a1a26f2fb




                                                                               

open Filter
open scoped BigOperators Pointwise
open scoped Topology

universe u

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]
variable {ι : Type u} [Fintype ι]

                                                                                          
                                                                                                   
                                                                                                    
                      
recall subdifferential
recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall sum_subdifferential_subset_subdifferential_add

                                                                                                

private lemma recovered_0
    (x : E) :
    ∂ (fun _ : E ↦ (0 : EReal))(x) = ({0} : Set (Module.Dual ℝ E)) := by
  first
  | exact _root_.subdifferential_zero
  | exact _root_.subdifferential_zero (x := x)
  | solve | apply _root_.subdifferential_zero <;> assumption
  | solve | symm; apply _root_.subdifferential_zero <;> assumption

#print axioms recovered_0
omit [Fintype ι] in
                                                                                             
                                                                          

private theorem recovered_1
    (f : ι → E → EReal) (x : E) (s : Finset ι) :
    s.sum (fun i ↦ ∂ (f i)(x)) ⊆ ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) := by
  first
  | exact _root_.sum_subdifferential_subset_subdifferential_finset_sumOn
  | exact _root_.sum_subdifferential_subset_subdifferential_finset_sumOn (f := f) (x := x) (s := s)
  | solve | apply _root_.sum_subdifferential_subset_subdifferential_finset_sumOn <;> assumption
  | solve | symm; apply _root_.sum_subdifferential_subset_subdifferential_finset_sumOn <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : ι → E → EReal) (x : E) :
    (∑ i, ∂ f i(x)) ⊆ ∂ (fun y ↦ ∑ i, f i y)(x) := by
  first
  | exact _root_.sum_subdifferential_subset_subdifferential_finset_sum
  | exact _root_.sum_subdifferential_subset_subdifferential_finset_sum (f := f) (x := x)
  | solve | apply _root_.sum_subdifferential_subset_subdifferential_finset_sum <;> assumption
  | solve | symm; apply _root_.sum_subdifferential_subset_subdifferential_finset_sum <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : ι → E → EReal) (x : E)
    (hproper : ∀ i, IsProperExtendedRealFunction (f i))
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, effective_domain (f i)) :
    (∑ i, ∂ f i(x)) ⊆ ∂ (fun y ↦ ∑ i, f i y)(x) := by
  first
  | exact _root_.sum_subdifferential_subset_subdifferential_finset_sum_of_proper_convex
  | exact _root_.sum_subdifferential_subset_subdifferential_finset_sum_of_proper_convex (f := f) (x := x) (hproper := hproper) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.sum_subdifferential_subset_subdifferential_finset_sum_of_proper_convex <;> assumption
  | solve | symm; apply _root_.sum_subdifferential_subset_subdifferential_finset_sum_of_proper_convex <;> assumption

#print axioms recovered_3
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type u} [Fintype ι]

recall finite_domain
recall effective_domain
recall IsProperExtendedRealFunction
recall finite_domain_eq_effective_domain
recall subdifferential_add_eq_sum_subdifferential_of_mem_interiors
recall properExtendedRealFunctionOfConvexInteriorFiniteDomain
recall exists_real_has_directional_derivative_at_of_convex_interior_point
recall eventuallyMemFiniteDomainAlong
recall tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt
recall directionalDerivativeIsProperExtendedRealFunction
recall directional_derivative_is_convex_function
recall memInterior_finiteDomain_add_of_memInteriors
recall directionalDerivativeToReal_add_le_of_memInteriors
recall exists_linearSplit_le_sublinearSum
recall value_ge_value_add_directional_derivative_of_mem_effective_domain

                                                                                 
                                                                                            
                                                              

omit [Fintype ι] in
                                                                                                
                                                

private theorem recovered_4
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))) :
    is_convex_function (fun y ↦ s.sum (fun i ↦ f i y)) := by
  first
  | exact _root_.is_convex_function_finset_sumOn
  | exact _root_.is_convex_function_finset_sumOn (f := f) (x := x) (s := s) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.is_convex_function_finset_sumOn <;> assumption
  | solve | symm; apply _root_.is_convex_function_finset_sumOn <;> assumption

#print axioms recovered_4
omit [Fintype ι] in
                                                                                              
                                                             

private theorem recovered_5
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))) :
    x ∈ interior (finite_domain (fun y ↦ s.sum (fun i ↦ f i y))) := by
  first
  | exact _root_.memInterior_finiteDomain_finset_sumOn
  | exact _root_.memInterior_finiteDomain_finset_sumOn (f := f) (x := x) (s := s) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.memInterior_finiteDomain_finset_sumOn <;> assumption
  | solve | symm; apply _root_.memInterior_finiteDomain_finset_sumOn <;> assumption

#print axioms recovered_5

private lemma recovered_6
    {f : E → EReal} {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal) := by
  first
  | exact _root_.directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain
  | exact _root_.directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain (f := f) (x := x) (v := v) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain <;> assumption
  | solve | symm; apply _root_.directionalDerivative_eq_coe_toReal_of_memInterior_finiteDomain <;> assumption

#print axioms recovered_6

private lemma recovered_7
    {f : E → EReal} {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  first
  | exact _root_.directionalDerivativeToReal_add_le_at_interior_finiteDomain
  | exact _root_.directionalDerivativeToReal_add_le_at_interior_finiteDomain (f := f) (x := x) (u := u) (v := v) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeToReal_add_le_at_interior_finiteDomain <;> assumption
  | solve | symm; apply _root_.directionalDerivativeToReal_add_le_at_interior_finiteDomain <;> assumption

#print axioms recovered_7

private lemma recovered_8
    {f : E → EReal} {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  first
  | exact _root_.directionalDerivativeToRealSublinear_of_memInterior_finiteDomain
  | exact _root_.directionalDerivativeToRealSublinear_of_memInterior_finiteDomain (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeToRealSublinear_of_memInterior_finiteDomain <;> assumption
  | solve | symm; apply _root_.directionalDerivativeToRealSublinear_of_memInterior_finiteDomain <;> assumption

#print axioms recovered_8

private lemma recovered_9
    {f : E → EReal} {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal) :
    g ∈ ∂ f(x) := by
  first
  | exact _root_.dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain
  | exact _root_.dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain (f := f) (x := x) (hconvex := hconvex) (hx := hx) (g := g) (hg_dom := hg_dom)
  | solve | apply _root_.dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain <;> assumption
  | solve | symm; apply _root_.dominatedLinearFunctional_memSubdifferential_of_memInterior_finiteDomain <;> assumption

#print axioms recovered_9

private lemma recovered_10
    {f : E → EReal} {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  first
  | exact _root_.subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain
  | exact _root_.subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx) (g := g) (hg := hg)
  | solve | apply _root_.subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain <;> assumption
  | solve | symm; apply _root_.subgradientPairing_leDirectionalDerivative_of_memInterior_finiteDomain <;> assumption

#print axioms recovered_10

private lemma recovered_11
    {f₁ f₂ : E → EReal} {x : E}
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂))
    {g : Module.Dual ℝ E}
    (hg : g ∈ ∂(f₁ + f₂)(x)) :
    g ∈ ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact _root_.mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior
  | exact _root_.mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior (f₁ := f₁) (f₂ := f₂) (x := x) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂) (g := g) (hg := hg)
  | solve | apply _root_.mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior <;> assumption
  | solve | symm; apply _root_.mem_sum_subdifferential_of_mem_subdifferential_add_at_commonInterior <;> assumption

#print axioms recovered_11

private theorem recovered_12
    (f₁ f₂ : E → EReal) (x : E)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact _root_.subdifferential_add_eq_sum_subdifferential_at_commonInterior
  | exact _root_.subdifferential_add_eq_sum_subdifferential_at_commonInterior (f₁ := f₁) (f₂ := f₂) (x := x) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.subdifferential_add_eq_sum_subdifferential_at_commonInterior <;> assumption
  | solve | symm; apply _root_.subdifferential_add_eq_sum_subdifferential_at_commonInterior <;> assumption

#print axioms recovered_12
omit [Fintype ι] in
                                                                                                
                                                        

private theorem recovered_13
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hx : ∀ i ∈ s, x ∈ interior (finite_domain (f i))) :
    ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) = s.sum (fun i ↦ ∂ (f i)(x)) := by
  first
  | exact _root_.subdifferential_finset_sum_eq_sum_subdifferential_sumOn
  | exact _root_.subdifferential_finset_sum_eq_sum_subdifferential_sumOn (f := f) (x := x) (s := s) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential_finset_sum_eq_sum_subdifferential_sumOn <;> assumption
  | solve | symm; apply _root_.subdifferential_finset_sum_eq_sum_subdifferential_sumOn <;> assumption

#print axioms recovered_13

theorem recovered_14
    (f : ι → E → EReal) (x : E)
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, interior (finite_domain (f i))) :
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ f i(x) := by
  first
  | exact _root_.subdifferential_finset_sum_eq_sum_subdifferential
  | exact _root_.subdifferential_finset_sum_eq_sum_subdifferential (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential_finset_sum_eq_sum_subdifferential <;> assumption
  | solve | symm; apply _root_.subdifferential_finset_sum_eq_sum_subdifferential <;> assumption

#print axioms recovered_14

theorem recovered_15
    (f : ι → E → EReal) (x : E)
    (hproper : ∀ i, IsProperExtendedRealFunction (f i))
    (hconvex : ∀ i, is_convex_function (f i))
    (hx : x ∈ ⋂ i, interior (effective_domain (f i))) :
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ f i(x) := by
  first
  | exact _root_.subdifferential_finset_sum_eq_sum_subdifferential_of_mem_iInter_interior
  | exact _root_.subdifferential_finset_sum_eq_sum_subdifferential_of_mem_iInter_interior (f := f) (x := x) (hproper := hproper) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential_finset_sum_eq_sum_subdifferential_of_mem_iInter_interior <;> assumption
  | solve | symm; apply _root_.subdifferential_finset_sum_eq_sum_subdifferential_of_mem_iInter_interior <;> assumption

#print axioms recovered_15
end



end Recovery_F_b19c7729efc9402a1a26f2fb
