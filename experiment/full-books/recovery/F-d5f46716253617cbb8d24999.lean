import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import ReasLib.Analysis.Calculus.DirectionalDerivative
import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Convex.FiniteDomain
import ReasLib.Analysis.Convex.SubdifferentialAffine
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d5f46716253617cbb8d24999








                                                                               

universe u v

section

variable {V : Type u} {E : Type v}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup E] [Module ℝ E]

                                                       
                                                                                            
                                                                                                  
                                                                                                
                                                                                                 
                                                         

recall subdifferential

                                                                                    
                                                        
                                                                       
                                                                                               
                                   
                                                                                             
                                                                                           
                                                                                               
                                                                                           
                                                               

theorem recovered_0
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V) :
    φ.linear.dualMap '' ∂ f(φ x) ⊆
      ∂ (fun y ↦ f (φ y))(x) := by
  first
  | exact _root_.subdifferential_precompose_affineMap_subset
  | exact _root_.subdifferential_precompose_affineMap_subset (f := f) (φ := φ) (x := x)
  | solve | apply _root_.subdifferential_precompose_affineMap_subset <;> assumption
  | solve | symm; apply _root_.subdifferential_precompose_affineMap_subset <;> assumption

#print axioms recovered_0
end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

recall finite_domain

omit [FiniteDimensional ℝ V] in
                                                                                                   

@[simp] lemma recovered_1
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) :
    finite_domain (fun y ↦ f (φ y)) = φ ⁻¹' finite_domain f := by
  first
  | exact _root_.finite_domain_precompose_affineMap_eq_preimage
  | exact _root_.finite_domain_precompose_affineMap_eq_preimage (f := f) (φ := φ)
  | solve | apply _root_.finite_domain_precompose_affineMap_eq_preimage <;> assumption
  | solve | symm; apply _root_.finite_domain_precompose_affineMap_eq_preimage <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hφx : φ x ∈ interior (finite_domain f)) :
    x ∈ interior (finite_domain (fun y ↦ f (φ y))) := by
  first
  | exact _root_.mem_interior_finiteDomain_precompose_affineMap
  | exact _root_.mem_interior_finiteDomain_precompose_affineMap (f := f) (φ := φ) (x := x) (hφx := hφx)
  | solve | apply _root_.mem_interior_finiteDomain_precompose_affineMap <;> assumption
  | solve | symm; apply _root_.mem_interior_finiteDomain_precompose_affineMap <;> assumption

#print axioms recovered_2
end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

recall finite_domain

                                                                                             
                                                      

lemma recovered_3
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x d : V) :
    directional_derivative (fun y ↦ f (φ y)) x d =
      directional_derivative f (φ x) (φ.linear d) := by
  first
  | exact _root_.directional_derivative_precompose_affineMap
  | exact _root_.directional_derivative_precompose_affineMap (f := f) (φ := φ) (x := x) (d := d)
  | solve | apply _root_.directional_derivative_precompose_affineMap <;> assumption
  | solve | symm; apply _root_.directional_derivative_precompose_affineMap <;> assumption

#print axioms recovered_3
end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

recall finite_domain

                                                                                                 
               

lemma recovered_4
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ V}
    (hg : g ∈ ∂(fun y ↦ f (φ y))(x)) :
    g ∈ φ.linear.ker.dualAnnihilator := by
  first
  | exact _root_.subgradient_precompose_affineMap_mem_dualAnnihilator
  | exact _root_.subgradient_precompose_affineMap_mem_dualAnnihilator (f := f) (φ := φ) (x := x) (hconvex := hconvex) (hφx := hφx) (g := g) (hg := hg)
  | solve | apply _root_.subgradient_precompose_affineMap_mem_dualAnnihilator <;> assumption
  | solve | symm; apply _root_.subgradient_precompose_affineMap_mem_dualAnnihilator <;> assumption

#print axioms recovered_4
end

section

variable {V : Type u} {E : Type v}
variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

recall finite_domain

omit [FiniteDimensional ℝ E] in
                                                                                       
                                                                 

lemma recovered_5
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f))
    {g : Module.Dual ℝ V}
    (hg : g ∈ ∂(fun y ↦ f (φ y))(x)) (v : V) :
    g v ≤ (directional_derivative f (φ x) (φ.linear v)).toReal := by
  first
  | exact _root_.subgradient_precompose_affineMap_le_targetDirectionalDerivative
  | exact _root_.subgradient_precompose_affineMap_le_targetDirectionalDerivative (f := f) (φ := φ) (x := x) (hconvex := hconvex) (hφx := hφx) (g := g) (hg := hg) (v := v)
  | solve | apply _root_.subgradient_precompose_affineMap_le_targetDirectionalDerivative <;> assumption
  | solve | symm; apply _root_.subgradient_precompose_affineMap_le_targetDirectionalDerivative <;> assumption

#print axioms recovered_5
omit [FiniteDimensional ℝ E] in
                                                                            
                                                                                 
                                                                                           
                                                                                        
                                                                                              
                                         

theorem recovered_6
    (f : E → EReal) (φ : V →ᵃ[ℝ] E) (x : V)
    (hconvex : is_convex_function f)
    (hφx : φ x ∈ interior (finite_domain f)) :
    ∂ (fun y ↦ f (φ y))(x) =
      φ.linear.dualMap '' ∂ f(φ x) := by
  first
  | exact _root_.subdifferential_precompose_affineMap_eq
  | exact _root_.subdifferential_precompose_affineMap_eq (f := f) (φ := φ) (x := x) (hconvex := hconvex) (hφx := hφx)
  | solve | apply _root_.subdifferential_precompose_affineMap_eq <;> assumption
  | solve | symm; apply _root_.subdifferential_precompose_affineMap_eq <;> assumption

#print axioms recovered_6
end



end Recovery_F_d5f46716253617cbb8d24999
