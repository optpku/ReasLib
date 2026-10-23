import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_3
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import ReasLib.Analysis.Optimization.CompositeProblem
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d64b11e60b7a13d1c59e9260








                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                               
                                                                                                
                                                                                        
                                                                         
                                                                                             
                                                                                           
                                                                                             
                                                                                            
               

                                                            
                                                                                             
                                                                            
                                                                               
                                                                                      
                                                                               

class recovered_structure_0
    (f g : E → EReal) (XStar : outParam (Set E)) (FOpt : outParam ℝ) (Lf : NNReal) : Prop where
  f_ne_bot : ∀ x, f x ≠ ⊥
  g_proper : IsProperExtendedRealFunction g
  f_closed : LowerSemicontinuous f
  g_closed : LowerSemicontinuous g
  g_convex : is_convex_function g
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain g ⊆ interior (effective_domain f)
  f_toReal_smooth_on_interior_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf
  optimal_set_eq :
    XStar = unconstrained_problem_solutions (composite_model_objective f g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB (Set.range (composite_model_objective f g)) (FOpt : EReal)


theorem recovered_structure_equivalence_0 (f g : E → EReal) (XStar : outParam (Set E)) (FOpt : outParam ℝ) (Lf : NNReal) : recovered_structure_0 (f := f) (g := g) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) ↔ (_root_.IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) := by
  constructor
  · intro h
    exact {
      f_ne_bot := h.f_ne_bot,
      g_proper := h.g_proper,
      f_closed := h.f_closed,
      g_closed := h.g_closed,
      g_convex := h.g_convex,
      f_effective_domain_convex := h.f_effective_domain_convex,
      g_effective_domain_subset_interior_f_effective_domain := h.g_effective_domain_subset_interior_f_effective_domain,
      f_toReal_smooth_on_interior_effective_domain := h.f_toReal_smooth_on_interior_effective_domain,
      optimal_set_eq := h.optimal_set_eq,
      optimal_set_nonempty := h.optimal_set_nonempty,
      optimal_value_isGLB := h.optimal_value_isGLB }
  · intro h
    exact {
      f_ne_bot := h.f_ne_bot,
      g_proper := h.g_proper,
      f_closed := h.f_closed,
      g_closed := h.g_closed,
      g_convex := h.g_convex,
      f_effective_domain_convex := h.f_effective_domain_convex,
      g_effective_domain_subset_interior_f_effective_domain := h.g_effective_domain_subset_interior_f_effective_domain,
      f_toReal_smooth_on_interior_effective_domain := h.f_toReal_smooth_on_interior_effective_domain,
      optimal_set_eq := h.optimal_set_eq,
      optimal_set_nonempty := h.optimal_set_nonempty,
      optimal_value_isGLB := h.optimal_value_isGLB }
#print axioms recovered_structure_equivalence_0
abbrev IsCompositeSmoothMinimizationProblem := @recovered_structure_0
namespace IsCompositeSmoothMinimizationProblem

variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}

                                                                                         
                                                               

theorem recovered_1
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    (effective_domain f).Nonempty := by
  rcases h.g_proper.effective_domain_nonempty with ⟨x, hx⟩
  exact ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩
#print axioms IsCompositeSmoothMinimizationProblem.recovered_1
alias «f_effective_domain_nonempty» := IsCompositeSmoothMinimizationProblem.recovered_1

theorem recovered_2
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f := by
  exact { ne_bot := h.f_ne_bot, effective_domain_nonempty := h.f_effective_domain_nonempty }
#print axioms IsCompositeSmoothMinimizationProblem.recovered_2
alias «f_proper» := IsCompositeSmoothMinimizationProblem.recovered_2

instance recovered_3
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction f :=
  h.f_proper

                                                                               

theorem recovered_owner_equation_3 (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) : IsCompositeSmoothMinimizationProblem.recovered_3 (h := h) = (_root_.IsCompositeSmoothMinimizationProblem.instIsProperExtendedRealFunctionOfIsCompositeSmoothMinimizationProblem ((recovered_structure_equivalence_0 f g XStar FOpt Lf).mp h)) := by apply Subsingleton.elim
#print axioms recovered_owner_equation_3
#print axioms IsCompositeSmoothMinimizationProblem.recovered_3
noncomputable abbrev instIsProperExtendedRealFunctionOfIsCompositeSmoothMinimizationProblem := @IsCompositeSmoothMinimizationProblem.recovered_3

instance recovered_4
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    IsProperExtendedRealFunction g :=
  h.g_proper

                                                                                             
                        

theorem recovered_owner_equation_4 (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) : IsCompositeSmoothMinimizationProblem.recovered_4 (h := h) = (_root_.IsCompositeSmoothMinimizationProblem.instIsProperExtendedRealFunctionRight ((recovered_structure_equivalence_0 f g XStar FOpt Lf).mp h)) := by apply Subsingleton.elim
#print axioms recovered_owner_equation_4
#print axioms IsCompositeSmoothMinimizationProblem.recovered_4
noncomputable abbrev instIsProperExtendedRealFunctionRightOfIsCompositeSmoothMinimizationProblem := @IsCompositeSmoothMinimizationProblem.recovered_4

instance recovered_5
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (LowerSemicontinuous g) :=
  ⟨h.g_closed⟩

                                                                                             
             

theorem recovered_owner_equation_5 (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) : IsCompositeSmoothMinimizationProblem.recovered_5 (h := h) = (_root_.IsCompositeSmoothMinimizationProblem.instFactLowerSemicontinuousRightOfIsCompositeSmoothMinimizationProblem ((recovered_structure_equivalence_0 f g XStar FOpt Lf).mp h)) := by apply Subsingleton.elim
#print axioms recovered_owner_equation_5
#print axioms IsCompositeSmoothMinimizationProblem.recovered_5
noncomputable abbrev instFactLowerSemicontinuousRightOfIsCompositeSmoothMinimizationProblem := @IsCompositeSmoothMinimizationProblem.recovered_5

instance recovered_6
    (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) :
    Fact (is_convex_function g) :=
  ⟨h.g_convex⟩


theorem recovered_owner_equation_6 (h : IsCompositeSmoothMinimizationProblem f g XStar FOpt Lf) : IsCompositeSmoothMinimizationProblem.recovered_6 (h := h) = (_root_.IsCompositeSmoothMinimizationProblem.instFactIsConvexFunctionRightOfIsCompositeSmoothMinimizationProblem ((recovered_structure_equivalence_0 f g XStar FOpt Lf).mp h)) := by apply Subsingleton.elim
#print axioms recovered_owner_equation_6
#print axioms IsCompositeSmoothMinimizationProblem.recovered_6
noncomputable abbrev instFactIsConvexFunctionRightOfIsCompositeSmoothMinimizationProblem := @IsCompositeSmoothMinimizationProblem.recovered_6
end IsCompositeSmoothMinimizationProblem

end



end Recovery_F_d64b11e60b7a13d1c59e9260
