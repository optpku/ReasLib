import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_25
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Semicontinuity.Basic
import ReasLib.Analysis.Convex.StrongConvexity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cb2cb50fe7c0aaac9831071a











                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                     
                                                                                              
                                                                                                  
                                                                 

                                                                                                  
                                                                                               
                                                                                                   
                                                                                      
                                                                                
omit [FiniteDimensional ℝ E] in
                                                                                             
                                 

lemma recovered_0
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    is_convex_function f := by
  first
  | exact _root_.isConvexFunction_of_isStronglyConvex
  | exact _root_.isConvexFunction_of_isStronglyConvex (f := f) (σ := σ) (hf := hf)
  | solve | apply _root_.isConvexFunction_of_isStronglyConvex <;> assumption
  | solve | symm; apply _root_.isConvexFunction_of_isStronglyConvex <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                                
                                                                                            

lemma recovered_1
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
      f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.strongConvexSubgradientLowerBound
  | exact _root_.strongConvexSubgradientLowerBound (f := f) (σ := σ) (hσ := hσ) (h_ne_bot := h_ne_bot) (hstrong := hstrong)
  | solve | apply _root_.strongConvexSubgradientLowerBound <;> assumption
  | solve | symm; apply _root_.strongConvexSubgradientLowerBound <;> assumption

#print axioms recovered_1

lemma recovered_2
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (x0 : E) (hx0 : x0 ∈ effective_domain f) {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x0)) :
    ∀ a : ℝ, Bornology.IsBounded {x | f x ≤ (a : EReal)} := by
  first
  | exact _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient
  | exact _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient (f := f) (σ := σ) (hf := hf) (x0 := x0) (hx0 := hx0) (g := g) (hg := hg)
  | solve | apply _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient <;> assumption
  | solve | symm; apply _root_.boundedRealSublevelSets_of_stronglyConvexSubgradient <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (hdom : (effective_domain f).Nonempty) (hclosed : LowerSemicontinuous f) :
    ∃! xStar : E, IsMinOn f Set.univ xStar := by
  first
  | exact _root_.existsUnique_isMinOn_univ_of_closed_strongly_convex
  | exact _root_.existsUnique_isMinOn_univ_of_closed_strongly_convex (f := f) (σ := σ) (hf := hf) (hdom := hdom) (hclosed := hclosed)
  | solve | apply _root_.existsUnique_isMinOn_univ_of_closed_strongly_convex <;> assumption
  | solve | symm; apply _root_.existsUnique_isMinOn_univ_of_closed_strongly_convex <;> assumption

#print axioms recovered_3
omit [FiniteDimensional ℝ E] in
                                                                                              
                                                                                               
                                                                         
                                        

theorem recovered_4
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar) (x : E) (hx : x ∈ effective_domain f) :
    f x ≥ f xStar + ((((σ / 2) * ‖x - xStar‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.lower_quadratic_bound_of_isMinOn_of_strongly_convex
  | exact _root_.lower_quadratic_bound_of_isMinOn_of_strongly_convex (f := f) (σ := σ) (hf := hf) (xStar := xStar) (hxStar := hxStar) (x := x) (hx := hx)
  | solve | apply _root_.lower_quadratic_bound_of_isMinOn_of_strongly_convex <;> assumption
  | solve | symm; apply _root_.lower_quadratic_bound_of_isMinOn_of_strongly_convex <;> assumption

#print axioms recovered_4
end



end Recovery_F_cb2cb50fe7c0aaac9831071a
