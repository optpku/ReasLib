import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_2
import ReasLib.Analysis.Convex.EffectiveDomainInterior
import ReasLib.Analysis.Convex.Separation
import ReasLib.Analysis.Convex.SubdifferentialExistence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bad0f4fdb2d7675b9f773b60









                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                           
                                                                                    
                                                                                                
                                                                                              
                                                                                        
                                                                                               
                                                                                                
                                
recall effective_domain
recall is_convex_function
recall subdifferential
recall subdifferential_domain
recall mem_subdifferential_domain
recall intrinsicInterior

                                                                                                 
                                                                                           
                                                                                                 
                                                                                                
                                                                                                
                                                                 
                                                                                              
       

lemma recovered_0
    (f : E → EReal) (x : E) (hx : x ∈ effective_domain f) (hfx : f x = ⊥) :
    (0 : Module.Dual ℝ E) ∈ ∂ f(x) := by
  first
  | exact _root_.zero_mem_subdifferential_of_eq_bot
  | exact _root_.zero_mem_subdifferential_of_eq_bot (f := f) (x := x) (hx := hx) (hfx := hfx)
  | solve | apply _root_.zero_mem_subdifferential_of_eq_bot <;> assumption
  | solve | symm; apply _root_.zero_mem_subdifferential_of_eq_bot <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) (x : E) (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) :
    (0 : (affineSpan ℝ (effective_domain f)).direction) ∈
      interior
        {v : (affineSpan ℝ (effective_domain f)).direction | x + (v : E) ∈ effective_domain f} := by
  first
  | exact _root_.translatedEffectiveDomainZero_mem_interior
  | exact _root_.translatedEffectiveDomainZero_mem_interior (f := f) (x := x) (hx := hx)
  | solve | apply _root_.translatedEffectiveDomainZero_mem_interior <;> assumption
  | solve | symm; apply _root_.translatedEffectiveDomainZero_mem_interior <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) (hfx : f x ≠ ⊥) :
    ∀ y ∈ effective_domain f, f y ≠ ⊥ := by
  first
  | exact _root_.neBot_on_effectiveDomain_of_neBot_at_relativeInterior
  | exact _root_.neBot_on_effectiveDomain_of_neBot_at_relativeInterior (f := f) (x := x) (hconv := hconv) (hx := hx) (hfx := hfx)
  | solve | apply _root_.neBot_on_effectiveDomain_of_neBot_at_relativeInterior <;> assumption
  | solve | symm; apply _root_.neBot_on_effectiveDomain_of_neBot_at_relativeInterior <;> assumption

#print axioms recovered_2

lemma recovered_3
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {domP : Set P} {φ : P → ℝ} (hφ : ConvexOn ℝ domP φ) (hzero_dom : (0 : P) ∈ domP) :
    ∃ L : StrongDual ℝ (P × ℝ), L ≠ 0 ∧
      ∀ p : P × ℝ, p.1 ∈ domP → φ p.1 ≤ p.2 → L p ≤ L (0, φ 0) := by
  first
  | exact _root_.supportAtGraphPoint_of_convexEpigraph
  | exact _root_.supportAtGraphPoint_of_convexEpigraph (P := P) (domP := domP) (φ := φ) (hφ := hφ) (hzero_dom := hzero_dom)
  | solve | apply _root_.supportAtGraphPoint_of_convexEpigraph <;> assumption
  | solve | symm; apply _root_.supportAtGraphPoint_of_convexEpigraph <;> assumption

#print axioms recovered_3

lemma recovered_4
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {domP : Set P} {φ : P → ℝ} {L : StrongDual ℝ (P × ℝ)}
    (hzero_int : (0 : P) ∈ interior domP) (hLne : L ≠ 0)
    (hLsup : ∀ p : P × ℝ, p.1 ∈ domP → φ p.1 ≤ p.2 → L p ≤ L (0, φ 0)) :
    L (0, (1 : ℝ)) < 0 := by
  first
  | exact _root_.verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph
  | exact _root_.verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph (P := P) (domP := domP) (φ := φ) (L := L) (hzero_int := hzero_int) (hLne := hLne) (hLsup := hLsup)
  | solve | apply _root_.verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph <;> assumption
  | solve | symm; apply _root_.verticalCoefficient_strictlyNegative_of_supportOnConvexEpigraph <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) :
    (∂ f(x)).Nonempty := by
  first
  | exact _root_.subdifferential_nonempty_at_relativeInterior_point
  | exact _root_.subdifferential_nonempty_at_relativeInterior_point (f := f) (x := x) (hconv := hconv) (hx := hx)
  | solve | apply _root_.subdifferential_nonempty_at_relativeInterior_point <;> assumption
  | solve | symm; apply _root_.subdifferential_nonempty_at_relativeInterior_point <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (x : E) (hconv : is_convex_function f)
    (hx : x ∈ intrinsicInterior ℝ (effective_domain f)) :
    x ∈ subdifferential_domain f := by
  first
  | exact _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain
  | exact _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain (f := f) (x := x) (hconv := hconv) (hx := hx)
  | solve | apply _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_domain_of_mem_intrinsicInterior_effective_domain <;> assumption

#print axioms recovered_6
end



end Recovery_F_bad0f4fdb2d7675b9f773b60
