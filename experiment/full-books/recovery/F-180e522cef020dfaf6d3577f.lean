import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_18
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.Optimization.RadialProximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_180e522cef020dfaf6d3577f





                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] Classical.propDecidable

                                                                                                  
                                                                      
                                                                                                
                                                                                                
                                         

                                                                                            
                                                                                               
                                                                                                 
                                 

                                                                                                
                                                                                             
                                                                                            
                                                                                              
                                                                                              
                                                                                               
                                                                                              
                  
section NormComposition

variable [Nontrivial E]
variable (g : ℝ → EReal) (hproper : IsProperExtendedRealFunction g)
variable (hclosed : LowerSemicontinuous g) (hconvex : is_convex_function g)
variable (hdom : ∀ t : ℝ, t < 0 → g t = ⊤)

include hproper hclosed hconvex hdom

                                                                                         
                                                         

lemma recovered_0 :
    ∃ s : ℝ, 0 ≤ s ∧ s ∈ effective_domain g := by
  first
  | exact _root_.existsNonnegativeEffectiveDomainPoint
  | solve | apply _root_.existsNonnegativeEffectiveDomainPoint <;> assumption
  | solve | symm; apply _root_.existsNonnegativeEffectiveDomainPoint <;> assumption

#print axioms recovered_0

lemma recovered_1 {a t : ℝ} (ht : t ∈ prox[g] a) : 0 ≤ t := by
  first
  | exact _root_.scalarProx_nonneg
  | exact _root_.scalarProx_nonneg (a := a) (t := t) (ht := ht)
  | solve | apply _root_.scalarProx_nonneg <;> assumption
  | solve | symm; apply _root_.scalarProx_nonneg <;> assumption

#print axioms recovered_1

lemma recovered_2 (x u : E) :
    proximal_objective g ‖x‖ ‖u‖ ≤ proximal_objective (g ∘ norm) x u := by
  first
  | exact _root_.scalarObjective_le_radialObjective
  | exact _root_.scalarObjective_le_radialObjective (x := x) (u := u)
  | solve | apply _root_.scalarObjective_le_radialObjective <;> assumption
  | solve | symm; apply _root_.scalarObjective_le_radialObjective <;> assumption

#print axioms recovered_2

lemma recovered_3
    {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    proximal_objective (g ∘ norm) x ((t / ‖x‖) • x) = proximal_objective g ‖x‖ t := by
  first
  | exact _root_.proximalObjective_radialLift_eq_scalar
  | exact _root_.proximalObjective_radialLift_eq_scalar (x := x) (hx := hx) (t := t) (ht := ht)
  | solve | apply _root_.proximalObjective_radialLift_eq_scalar <;> assumption
  | solve | symm; apply _root_.proximalObjective_radialLift_eq_scalar <;> assumption

#print axioms recovered_3

theorem recovered_4
    (x : E) :
    prox[g ∘ norm] x =
      if x = 0 then
        {u : E | ‖u‖ ∈ prox[g] 0}
      else
        (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖ := by
  first
  | exact _root_.prox_norm_composition_eq_piecewise
  | exact _root_.prox_norm_composition_eq_piecewise (x := x)
  | solve | apply _root_.prox_norm_composition_eq_piecewise <;> assumption
  | solve | symm; apply _root_.prox_norm_composition_eq_piecewise <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5
    : prox[g ∘ norm] (0 : E) = {u : E | ‖u‖ ∈ prox[g] 0} := by
  first
  | exact _root_.prox_norm_composition_at_zero
  | solve | apply _root_.prox_norm_composition_at_zero <;> assumption
  | solve | symm; apply _root_.prox_norm_composition_at_zero <;> assumption

#print axioms recovered_5

@[simp] theorem recovered_6 {u : E} :
    u ∈ prox[g ∘ norm] (0 : E) ↔ ‖u‖ ∈ prox[g] 0 := by
  first
  | exact _root_.mem_prox_norm_composition_at_zero_iff
  | exact _root_.mem_prox_norm_composition_at_zero_iff (u := u)
  | solve | apply _root_.mem_prox_norm_composition_at_zero_iff <;> assumption
  | solve | symm; apply _root_.mem_prox_norm_composition_at_zero_iff <;> assumption

#print axioms recovered_6

theorem recovered_7
    {x : E} (hx : x ≠ 0) :
    prox[g ∘ norm] x = (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖ := by
  first
  | exact _root_.prox_norm_composition_of_ne_zero
  | exact _root_.prox_norm_composition_of_ne_zero (x := x) (hx := hx)
  | solve | apply _root_.prox_norm_composition_of_ne_zero <;> assumption
  | solve | symm; apply _root_.prox_norm_composition_of_ne_zero <;> assumption

#print axioms recovered_7

theorem recovered_8
    {x u : E} (hx : x ≠ 0) :
    u ∈ prox[g ∘ norm] x ↔ ∃ t : ℝ, t ∈ prox[g] ‖x‖ ∧ (t / ‖x‖) • x = u := by
  first
  | exact _root_.mem_prox_norm_composition_of_ne_zero_iff
  | exact _root_.mem_prox_norm_composition_of_ne_zero_iff (x := x) (u := u) (hx := hx)
  | solve | apply _root_.mem_prox_norm_composition_of_ne_zero_iff <;> assumption
  | solve | symm; apply _root_.mem_prox_norm_composition_of_ne_zero_iff <;> assumption

#print axioms recovered_8
omit hproper hclosed hconvex hdom

end NormComposition

end


end


end Recovery_F_180e522cef020dfaf6d3577f
