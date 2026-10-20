import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import ReasLib.Analysis.Convex.ProperFunction
import ReasLib.Analysis.Convex.SubdifferentialGradient
import ReasLib.Analysis.Optimization.StationaryPoint
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7b2f9c5885e41f7f3cb5a86a











open InnerProductSpace (toDual)
open Filter
open scoped Pointwise Topology Gradient

                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

  
                                                                                                   
                                                                                            
                                                                                  
                                                                                      
                                                                                               
                                                                                                 
                                                                                            
                                                                        
                                                                                                 
                                                                                    
                    
  
recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall is_stationary_point

                                                                                                 
                                                                                             

section CompositeContext

variable {f g : E → EReal}

local notation "F" => fun x ↦ f x + g x

variable {xStar : E}

                                                                                              
                                                                     

lemma recovered_0
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hlocal : IsLocalMin F xStar)
    {y : E} (hy : y ∈ effective_domain g) :
    (g xStar).toReal - (g y).toReal ≤
      toDual ℝ E (∇ (fun z ↦ (f z).toReal) xStar) (y - xStar) := by
  first
  | exact _root_.compositeDirectionalLowerBound_of_isLocalMin
  | exact _root_.compositeDirectionalLowerBound_of_isLocalMin (hgproper := hgproper) (hgconvex := hgconvex) (hdom := hdom) (hxStar := hxStar) (hdiff := hdiff) (hlocal := hlocal) (y := y) (hy := hy)
  | solve | apply _root_.compositeDirectionalLowerBound_of_isLocalMin <;> assumption
  | solve | symm; apply _root_.compositeDirectionalLowerBound_of_isLocalMin <;> assumption

#print axioms recovered_0

lemma recovered_1
    (hfconvex : is_convex_function f)
    (hdiff : is_differentiable_at f xStar) :
    (toDual ℝ E (∇ (fun y ↦ (f y).toReal) xStar) : Module.Dual ℝ E) ∈
      subdifferential f xStar := by
  first
  | exact _root_.toDualGradient_mem_subdifferential_of_convex_differentiableAt
  | exact _root_.toDualGradient_mem_subdifferential_of_convex_differentiableAt (hfconvex := hfconvex) (hdiff := hdiff)
  | solve | apply _root_.toDualGradient_mem_subdifferential_of_convex_differentiableAt <;> assumption
  | solve | symm; apply _root_.toDualGradient_mem_subdifferential_of_convex_differentiableAt <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hfconvex : is_convex_function f)
    (hstat : is_stationary_point f g xStar) :
    (0 : Module.Dual ℝ E) ∈ subdifferential F xStar := by
  first
  | exact _root_.zero_mem_subdifferential_composite_of_isStationaryPoint
  | exact _root_.zero_mem_subdifferential_composite_of_isStationaryPoint (hfconvex := hfconvex) (hstat := hstat)
  | solve | apply _root_.zero_mem_subdifferential_composite_of_isStationaryPoint <;> assumption
  | solve | symm; apply _root_.zero_mem_subdifferential_composite_of_isStationaryPoint <;> assumption

#print axioms recovered_2
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                          
                    

lemma recovered_3
    (hfproper : IsProperExtendedRealFunction f)
    {y : E} (hy : y ∉ effective_domain g) :
    F y = ⊤ := by
  first
  | exact _root_.compositeObjective_eq_top_of_not_memEffectiveDomain
  | exact _root_.compositeObjective_eq_top_of_not_memEffectiveDomain (hfproper := hfproper) (y := y) (hy := hy)
  | solve | apply _root_.compositeObjective_eq_top_of_not_memEffectiveDomain <;> assumption
  | solve | symm; apply _root_.compositeObjective_eq_top_of_not_memEffectiveDomain <;> assumption

#print axioms recovered_3

theorem recovered_4
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hlocal : IsLocalMin F xStar) :
    is_stationary_point f g xStar := by
  first
  | exact _root_.is_stationary_point_of_isLocalMin
  | exact _root_.is_stationary_point_of_isLocalMin (hfproper := hfproper) (hgproper := hgproper) (hgconvex := hgconvex) (hdom := hdom) (hxStar := hxStar) (hdiff := hdiff) (hlocal := hlocal)
  | solve | apply _root_.is_stationary_point_of_isLocalMin <;> assumption
  | solve | symm; apply _root_.is_stationary_point_of_isLocalMin <;> assumption

#print axioms recovered_4

theorem recovered_5
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hfconvex : is_convex_function f) :
    IsMinOn F Set.univ xStar ↔
      is_stationary_point f g xStar := by
  first
  | exact _root_.isMinOn_univ_iff_is_stationary_point
  | exact _root_.isMinOn_univ_iff_is_stationary_point (hfproper := hfproper) (hgproper := hgproper) (hgconvex := hgconvex) (hdom := hdom) (hxStar := hxStar) (hdiff := hdiff) (hfconvex := hfconvex)
  | solve | apply _root_.isMinOn_univ_iff_is_stationary_point <;> assumption
  | solve | symm; apply _root_.isMinOn_univ_iff_is_stationary_point <;> assumption

#print axioms recovered_5

theorem recovered_6
    (hfproper : IsProperExtendedRealFunction f)
    (hgproper : IsProperExtendedRealFunction g)
    (hgconvex : is_convex_function g)
    (hdom : effective_domain g ⊆ interior (finite_domain f))
    (hxStar : xStar ∈ effective_domain g)
    (hdiff : is_differentiable_at f xStar)
    (hfconvex : is_convex_function f) :
    IsMinOn F (effective_domain g) xStar ↔
      is_stationary_point f g xStar := by
  first
  | exact _root_.isMinOn_iff_is_stationary_point
  | exact _root_.isMinOn_iff_is_stationary_point (hfproper := hfproper) (hgproper := hgproper) (hgconvex := hgconvex) (hdom := hdom) (hxStar := hxStar) (hdiff := hdiff) (hfconvex := hfconvex)
  | solve | apply _root_.isMinOn_iff_is_stationary_point <;> assumption
  | solve | symm; apply _root_.isMinOn_iff_is_stationary_point <;> assumption

#print axioms recovered_6
end CompositeContext

end


end


end Recovery_F_7b2f9c5885e41f7f3cb5a86a
