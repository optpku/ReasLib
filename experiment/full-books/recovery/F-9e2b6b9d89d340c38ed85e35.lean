import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_24
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import ReasLib.Analysis.Convex.FunctionScaling
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9e2b6b9d89d340c38ed85e35










                                                                               

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E]

  
                                                                                              
                                                                                                
                                                                                               
                                                                                           
                        
  

                                                                                              
                                                                                             
                                                                                           
                                              

def recovered_0 (f : E → EReal) (α : ℝ) (x : E) (lam : ℝ) : EReal :=
  sInf (f '' prox[((lam : EReal) • f)] x) - α

                                                                                                
                                                                                 
                                                                
                                                                                             
                                                                 
                                                                            

example : @recovered_0 = (by first | exact @_root_.level_set_projection_residual | (apply _root_.level_set_projection_residual <;> assumption) | (intros; apply _root_.level_set_projection_residual <;> assumption)) := rfl
#print axioms recovered_0
abbrev level_set_projection_residual (f : E → EReal) (α : ℝ) (x : E) (lam : ℝ) : EReal :=
  sInf (f '' prox[((lam : EReal) • f)] x) - α

                                                                                                
                                                                                 
                                                                
                                                                                             
                                                                 
                                                                            

theorem recovered_1
    (f : E → EReal) (α : ℝ) (x : E)
    (hproj_nonempty : (P[effective_domain f] x).Nonempty)
    (hproj_sublevel : P[effective_domain f] x ⊆ f ⁻¹' Set.Iic (α : EReal)) :
    P[f ⁻¹' Set.Iic (α : EReal)] x = P[effective_domain f] x := by
  first
  | exact _root_.projection_mapping_sublevel_eq_effective_domain
  | exact _root_.projection_mapping_sublevel_eq_effective_domain (f := f) (α := α) (x := x) (hproj_nonempty := hproj_nonempty) (hproj_sublevel := hproj_sublevel)
  | solve | apply _root_.projection_mapping_sublevel_eq_effective_domain <;> assumption
  | solve | symm; apply _root_.projection_mapping_sublevel_eq_effective_domain <;> assumption

#print axioms recovered_1
alias «projection_mapping_sublevel_eq_projection_effective_domain_of_projection_mem_sublevel» := recovered_1
section

variable [InnerProductSpace ℝ E] [ProperSpace E]

                                                                                                 
                                                                               

lemma recovered_2
    (f : E → EReal) (lam : PosReal) :
    realEpigraph (((lam : EReal) • f)) =
      (fun p : E × ℝ ↦ (p.1, p.2 / (lam : ℝ))) ⁻¹' realEpigraph f := by
  first
  | exact _root_.realEpigraph_scaled_function_eq_preimage_of_pos
  | exact _root_.realEpigraph_scaled_function_eq_preimage_of_pos (f := f) (lam := lam)
  | solve | apply _root_.realEpigraph_scaled_function_eq_preimage_of_pos <;> assumption
  | solve | symm; apply _root_.realEpigraph_scaled_function_eq_preimage_of_pos <;> assumption

#print axioms recovered_2
alias «realEpigraph_scaled_function_eq_preimage_of_pos» := recovered_2

lemma recovered_3
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (lam : PosReal) :
    IsProperExtendedRealFunction (((lam : EReal) • f)) ∧
      LowerSemicontinuous (((lam : EReal) • f)) ∧
      is_convex_function (((lam : EReal) • f)) := by
  first
  | exact _root_.scaled_function_proper_closed_convex_of_pos
  | exact _root_.scaled_function_proper_closed_convex_of_pos (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (lam := lam)
  | solve | apply _root_.scaled_function_proper_closed_convex_of_pos <;> assumption
  | solve | symm; apply _root_.scaled_function_proper_closed_convex_of_pos <;> assumption

#print axioms recovered_3
alias «scaled_function_proper_closed_convex_of_pos» := recovered_3

lemma recovered_4 {a : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (α : ℝ) :
    a - α = ((((a.toReal - α : ℝ))) : EReal) := by
  first
  | exact _root_.ereal_sub_real_eq_coe_sub
  | exact _root_.ereal_sub_real_eq_coe_sub (a := a) (ha_top := ha_top) (ha_bot := ha_bot) (α := α)
  | solve | apply _root_.ereal_sub_real_eq_coe_sub <;> assumption
  | solve | symm; apply _root_.ereal_sub_real_eq_coe_sub <;> assumption

#print axioms recovered_4
alias «ereal_sub_real_eq_coe_sub» := recovered_4

lemma recovered_5
    (f : E → EReal) (α : ℝ) (x : E) (lam : ℝ) (u : E)
    (hprox : prox[((lam : EReal) • f)] x = {u}) :
    level_set_projection_residual f α x lam = f u - α := by
  first
  | exact _root_.level_set_projection_residual_eq_of_scaled_prox_eq_singleton
  | exact _root_.level_set_projection_residual_eq_of_scaled_prox_eq_singleton (f := f) (α := α) (x := x) (lam := lam) (u := u) (hprox := hprox)
  | solve | apply _root_.level_set_projection_residual_eq_of_scaled_prox_eq_singleton <;> assumption
  | solve | symm; apply _root_.level_set_projection_residual_eq_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_5
alias «level_set_projection_residual_eq_of_scaled_prox_eq_singleton» := recovered_5

lemma recovered_6
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E) (lam : PosReal)
    {u : E} (hu : u ∈ prox[((lam : EReal) • f)] x) :
    u ∈ effective_domain f := by
  first
  | exact _root_.mem_effective_domain_of_mem_scaled_prox_of_pos
  | exact _root_.mem_effective_domain_of_mem_scaled_prox_of_pos (f := f) (hf_proper := hf_proper) (x := x) (lam := lam) (u := u) (hu := hu)
  | solve | apply _root_.mem_effective_domain_of_mem_scaled_prox_of_pos <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_of_mem_scaled_prox_of_pos <;> assumption

#print axioms recovered_6
alias «mem_effective_domain_of_mem_scaled_prox_of_pos» := recovered_6

lemma recovered_7
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E)
    (lam1 lam2 : PosReal) (hlt : (lam1 : ℝ) < (lam2 : ℝ)) {u1 u2 : E}
    (hu1 : u1 ∈ prox[((lam1 : EReal) • f)] x)
    (hu2 : u2 ∈ prox[((lam2 : EReal) • f)] x) :
    f u2 ≤ f u1 := by
  first
  | exact _root_.scaled_prox_function_value_antitone_of_le
  | exact _root_.scaled_prox_function_value_antitone_of_le (f := f) (hf_proper := hf_proper) (x := x) (lam1 := lam1) (lam2 := lam2) (hlt := hlt) (u1 := u1) (u2 := u2) (hu1 := hu1) (hu2 := hu2)
  | solve | apply _root_.scaled_prox_function_value_antitone_of_le <;> assumption
  | solve | symm; apply _root_.scaled_prox_function_value_antitone_of_le <;> assumption

#print axioms recovered_7
alias «scaled_prox_function_value_antitone_of_le» := recovered_7

lemma recovered_8
    (f : E → EReal) (α : ℝ) (x : E) (lam : PosReal) {u : E}
    (hu : u ∈ prox[((lam : EReal) • f)] x) (hlevel : f u = (α : EReal)) :
    u ∈ P[f ⁻¹' Set.Iic (α : EReal)] x := by
  first
  | exact _root_.mem_projection_mapping_sublevel_of_mem_scaled_prox_and_eq_level
  | exact _root_.mem_projection_mapping_sublevel_of_mem_scaled_prox_and_eq_level (f := f) (α := α) (x := x) (lam := lam) (u := u) (hu := hu) (hlevel := hlevel)
  | solve | apply _root_.mem_projection_mapping_sublevel_of_mem_scaled_prox_and_eq_level <;> assumption
  | solve | symm; apply _root_.mem_projection_mapping_sublevel_of_mem_scaled_prox_and_eq_level <;> assumption

#print axioms recovered_8
alias «mem_projection_mapping_sublevel_of_mem_scaled_prox_and_eq_level» := recovered_8

lemma recovered_9
    (f : E → EReal) (α : ℝ) (hf_convex : is_convex_function f) :
    Convex ℝ (f ⁻¹' Set.Iic (α : EReal)) := by
  first
  | exact _root_.sublevel_convex_of_is_convex_function
  | exact _root_.sublevel_convex_of_is_convex_function (f := f) (α := α) (hf_convex := hf_convex)
  | solve | apply _root_.sublevel_convex_of_is_convex_function <;> assumption
  | solve | symm; apply _root_.sublevel_convex_of_is_convex_function <;> assumption

#print axioms recovered_9
alias «sublevel_convex_of_is_convex_function» := recovered_9

theorem recovered_10
    (f : E → EReal) (α : ℝ) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (x : E) (lam : PosReal)
    (hphi : level_set_projection_residual f α x (lam : ℝ) = 0) :
    P[f ⁻¹' Set.Iic (α : EReal)] x = prox[((lam : EReal) • f)] x := by
  first
  | exact _root_.projection_mapping_sublevel_eq_scaled_prox
  | exact _root_.projection_mapping_sublevel_eq_scaled_prox (f := f) (α := α) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (lam := lam) (hphi := hphi)
  | solve | apply _root_.projection_mapping_sublevel_eq_scaled_prox <;> assumption
  | solve | symm; apply _root_.projection_mapping_sublevel_eq_scaled_prox <;> assumption

#print axioms recovered_10
alias «projection_mapping_sublevel_eq_scaled_prox_of_level_set_projection_residual_eq_zero» := recovered_10

theorem recovered_11
    (f : E → EReal) (α : ℝ) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (x : E) :
    AntitoneOn (level_set_projection_residual f α x) (Set.Ici 0) := by
  first
  | exact _root_.level_set_projection_residual_antitoneOn_nonneg
  | exact _root_.level_set_projection_residual_antitoneOn_nonneg (f := f) (α := α) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x)
  | solve | apply _root_.level_set_projection_residual_antitoneOn_nonneg <;> assumption
  | solve | symm; apply _root_.level_set_projection_residual_antitoneOn_nonneg <;> assumption

#print axioms recovered_11
alias «level_set_projection_residual_antitoneOn_nonneg» := recovered_11
end

end


end


end Recovery_F_9e2b6b9d89d340c38ed85e35
