import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_3
import ReasLib.Analysis.Convex.Conjugate.Smooth
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fbf20a6b0ae9fd828a8c57a0



















                                                                               

noncomputable section

open InnerProductSpace (toDualMap)
open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ω : E → EReal} {C : Set E} {σ : ℝ} {xk xNext gradf : E} {t : ℝ}

  
                                                                                                
                                                      
                                                                          
                                                                     
                                                                                               
            
                                                                                                
                                                                                

                                         
                                                                                                 
                                                                
                               
                                                              
                                                                                        
                                                                                  

                                                                                                  
                                                                                             
                                                                                                
                         

                                                                                         
                                                                 
                          
                                                                                                
                                                                        

theorem recovered_0
    (ω : E → EReal) (xk gradf : E) (t : ℝ) :
    (fun x ↦
      mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t x +
        (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal)) =
      fun x ↦ inner ℝ (t • gradf) x + B[ω] x xk := by
  first
  | exact _root_.mirror_descent_update_objective_add_constant_eq_bregman_form
  | exact _root_.mirror_descent_update_objective_add_constant_eq_bregman_form (ω := ω) (xk := xk) (gradf := gradf) (t := t)
  | solve | apply _root_.mirror_descent_update_objective_add_constant_eq_bregman_form <;> assumption
  | solve | symm; apply _root_.mirror_descent_update_objective_add_constant_eq_bregman_form <;> assumption

#print axioms recovered_0

theorem recovered_1
    (ω : E → EReal) (C : Set E) (xk xNext gradf : E) (t : ℝ) :
    (xNext ∈ C ∧
      IsMinOn (mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t) C xNext) ↔
      (xNext ∈ C ∧ IsMinOn (fun x ↦ inner ℝ (t • gradf) x + B[ω] x xk) C xNext) := by
  first
  | exact _root_.isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form
  | exact _root_.isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form (ω := ω) (C := C) (xk := xk) (xNext := xNext) (gradf := gradf) (t := t)
  | solve | apply _root_.isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form <;> assumption
  | solve | symm; apply _root_.isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form <;> assumption

#print axioms recovered_1
omit [FiniteDimensional ℝ E] in
                                                                                  
                                               

lemma recovered_2
    (hω : IsBregmanPotentialOn ω C σ) :
    effective_domain (ω + δ_ C) = C := by
  first
  | exact _root_.effectiveDomain_addIndicator_eq_of_isBregmanPotentialOn
  | exact _root_.effectiveDomain_addIndicator_eq_of_isBregmanPotentialOn (hω := hω)
  | solve | apply _root_.effectiveDomain_addIndicator_eq_of_isBregmanPotentialOn <;> assumption
  | solve | symm; apply _root_.effectiveDomain_addIndicator_eq_of_isBregmanPotentialOn <;> assumption

#print axioms recovered_2
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                              
                     

lemma recovered_3
    (hxC : xk ∈ C) :
    ((ω + δ_ C) xk).toReal = (ω xk).toReal := by
  first
  | exact _root_.toReal_addIndicator_eq_of_mem
  | exact _root_.toReal_addIndicator_eq_of_mem (hxC := hxC)
  | solve | apply _root_.toReal_addIndicator_eq_of_mem <;> assumption
  | solve | symm; apply _root_.toReal_addIndicator_eq_of_mem <;> assumption

#print axioms recovered_3
omit [FiniteDimensional ℝ E] in
                                                                                    
                        

lemma recovered_4
    (hω : IsBregmanPotentialOn ω C σ)
    {x : E} (hx : x ∈ C) :
    IsProperExtendedRealFunction (ω + δ_ C) := by
  first
  | exact _root_.constrainedPotential_proper_of_mem
  | exact _root_.constrainedPotential_proper_of_mem (hω := hω) (x := x) (hx := hx)
  | solve | apply _root_.constrainedPotential_proper_of_mem <;> assumption
  | solve | symm; apply _root_.constrainedPotential_proper_of_mem <;> assumption

#print axioms recovered_4

lemma recovered_5
    {x : E} (hx : x ∈ C) :
    inner ℝ (t • gradf) x + B[ω] x xk =
      ((ω + δ_ C) x).toReal -
        inner ℝ (∇ (fun y ↦ (ω y).toReal) xk - t • gradf) x +
        (inner ℝ (∇ (fun y ↦ (ω y).toReal) xk) xk - (ω xk).toReal) := by
  first
  | exact _root_.mirrorDescentBregmanObjective_eq_constrainedPotential_minus_pairing
  | exact _root_.mirrorDescentBregmanObjective_eq_constrainedPotential_minus_pairing (x := x) (hx := hx)
  | solve | apply _root_.mirrorDescentBregmanObjective_eq_constrainedPotential_minus_pairing <;> assumption
  | solve | symm; apply _root_.mirrorDescentBregmanObjective_eq_constrainedPotential_minus_pairing <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hω : IsBregmanPotentialOn ω C σ)
    {y : E} (hxNext : xNext ∈ C) (hy : y ∈ C) :
    (((inner ℝ (∇ (fun z ↦ (ω z).toReal) xk - t • gradf) (y - xNext) : ℝ)) : EReal) ≤
        (ω + δ_ C) y - (ω + δ_ C) xNext ↔
      inner ℝ (t • gradf) xNext + B[ω] xNext xk ≤ inner ℝ (t • gradf) y + B[ω] y xk := by
  first
  | exact _root_.constrainedPotentialGap_iff_mirrorDescentComparison
  | exact _root_.constrainedPotentialGap_iff_mirrorDescentComparison (hω := hω) (y := y) (hxNext := hxNext) (hy := hy)
  | solve | apply _root_.constrainedPotentialGap_iff_mirrorDescentComparison <;> assumption
  | solve | symm; apply _root_.constrainedPotentialGap_iff_mirrorDescentComparison <;> assumption

#print axioms recovered_6
omit [FiniteDimensional ℝ E] in
                                                                                              
                                                                                       

lemma recovered_7
    (hC_closed : IsClosed C)
    (hω : IsBregmanPotentialOn ω C σ)
    (hxk : xk ∈ C ∩ subdifferential_domain ω) :
    IsProperExtendedRealFunction (ω + δ_ C) ∧
      LowerSemicontinuous (ω + δ_ C) ∧
      is_convex_function (ω + δ_ C) := by
  first
  | exact _root_.constrainedPotential_properClosedConvex
  | exact _root_.constrainedPotential_properClosedConvex (hC_closed := hC_closed) (hω := hω) (hxk := hxk)
  | solve | apply _root_.constrainedPotential_properClosedConvex <;> assumption
  | solve | symm; apply _root_.constrainedPotential_properClosedConvex <;> assumption

#print axioms recovered_7
omit [FiniteDimensional ℝ E] in
                                                                                        
                                                                 

lemma recovered_8
    {f : E → EReal} (hf_proper : IsProperExtendedRealFunction f)
    {x : E} {y : Module.Dual ℝ E} (hy : y ∈ ∂f(x)) :
    Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(y) := by
  first
  | exact _root_.eval_mem_subdifferential_conjugate_of_mem_subdifferential
  | exact _root_.eval_mem_subdifferential_conjugate_of_mem_subdifferential (f := f) (hf_proper := hf_proper) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.eval_mem_subdifferential_conjugate_of_mem_subdifferential <;> assumption
  | solve | symm; apply _root_.eval_mem_subdifferential_conjugate_of_mem_subdifferential <;> assumption

#print axioms recovered_8

lemma recovered_9
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    {x : E} {y : Module.Dual ℝ E}
    (hy : Module.Dual.eval ℝ E x ∈ ∂(conjugate_function f)(y)) :
    y ∈ ∂ f(x) := by
  first
  | exact _root_.mem_subdifferential_of_eval_mem_subdifferential_conjugate
  | exact _root_.mem_subdifferential_of_eval_mem_subdifferential_conjugate (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (y := y) (hy := hy)
  | solve | apply _root_.mem_subdifferential_of_eval_mem_subdifferential_conjugate <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_of_eval_mem_subdifferential_conjugate <;> assumption

#print axioms recovered_9

lemma recovered_10
    {f : E → EReal}
    (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal)) :
    ∀ y : Module.Dual ℝ E, conjugate_function f y ≠ ⊥ ∧ conjugate_function f y < ⊤ := by
  first
  | exact _root_.conjugateFunctionFiniteEverywhere_of_proper_closed_strongConvexOn
  | exact _root_.conjugateFunctionFiniteEverywhere_of_proper_closed_strongConvexOn (f := f) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hstrong := hstrong)
  | solve | apply _root_.conjugateFunctionFiniteEverywhere_of_proper_closed_strongConvexOn <;> assumption
  | solve | symm; apply _root_.conjugateFunctionFiniteEverywhere_of_proper_closed_strongConvexOn <;> assumption

#print axioms recovered_10

lemma recovered_11
    {f : E → EReal}
    (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (g : E) :
    DifferentiableAt ℝ (fun y : E ↦ (((f∗) y).toReal)) g := by
  first
  | exact _root_.differentiableAt_primalConjugate_of_proper_closed_strongConvexOn
  | exact _root_.differentiableAt_primalConjugate_of_proper_closed_strongConvexOn (f := f) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hstrong := hstrong) (g := g)
  | solve | apply _root_.differentiableAt_primalConjugate_of_proper_closed_strongConvexOn <;> assumption
  | solve | symm; apply _root_.differentiableAt_primalConjugate_of_proper_closed_strongConvexOn <;> assumption

#print axioms recovered_11

lemma recovered_12 (x : E) :
    (((ContinuousLinearMap.coeLM ℝ).comp
        (InnerProductSpace.toDual ℝ E).toLinearEquiv.toLinearMap).dualMap
        (Module.Dual.eval ℝ E x)) =
      (toDualMap ℝ E x : Module.Dual ℝ E) := by
  first
  | exact _root_.dualMap_riesz_eval_eq_riesz
  | exact _root_.dualMap_riesz_eval_eq_riesz (x := x)
  | solve | apply _root_.dualMap_riesz_eval_eq_riesz <;> assumption
  | solve | symm; apply _root_.dualMap_riesz_eval_eq_riesz <;> assumption

#print axioms recovered_12

lemma recovered_13
    {f : E → EReal}
    (hconv : is_convex_function (conjugate_function f)) :
    is_convex_function (f∗) := by
  first
  | exact _root_.primalConjugate_convex
  | exact _root_.primalConjugate_convex (f := f) (hconv := hconv)
  | solve | apply _root_.primalConjugate_convex <;> assumption
  | solve | symm; apply _root_.primalConjugate_convex <;> assumption

#print axioms recovered_13

lemma recovered_14
    {a b c : EReal} (ha_ne_bot : a ≠ ⊥) (hb_ne_bot : b ≠ ⊥) (hc_ne_top : c ≠ ⊤) :
    c = a + b ↔ a = c - b := by
  first
  | exact _root_.eqAddIffLeftEqSubOfNeBot
  | exact _root_.eqAddIffLeftEqSubOfNeBot (a := a) (b := b) (c := c) (ha_ne_bot := ha_ne_bot) (hb_ne_bot := hb_ne_bot) (hc_ne_top := hc_ne_top)
  | solve | apply _root_.eqAddIffLeftEqSubOfNeBot <;> assumption
  | solve | symm; apply _root_.eqAddIffLeftEqSubOfNeBot <;> assumption

#print axioms recovered_14
omit [FiniteDimensional ℝ E] in
                                                                                               
                                               

lemma recovered_15
    {f : E → EReal} (hf_proper : IsProperExtendedRealFunction f)
    (x : E) (y : Module.Dual ℝ E) :
    (y x : EReal) = f x + conjugate_function f y ↔ y ∈ ∂ f(x) := by
  first
  | exact _root_.pairingEqAddConjugate_iff_memSubdifferential_ofProper
  | exact _root_.pairingEqAddConjugate_iff_memSubdifferential_ofProper (f := f) (hf_proper := hf_proper) (x := x) (y := y)
  | solve | apply _root_.pairingEqAddConjugate_iff_memSubdifferential_ofProper <;> assumption
  | solve | symm; apply _root_.pairingEqAddConjugate_iff_memSubdifferential_ofProper <;> assumption

#print axioms recovered_15

lemma recovered_16
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ z : E, (f∗) z ≠ ⊥ ∧ (f∗) z < ⊤)
    {x g : E} :
    ((toDualMap ℝ E x : Module.Dual ℝ E) ∈
        ∂ (fun y : E ↦ (((f∗) y).toReal : EReal))(g)) ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) := by
  first
  | exact _root_.PrimalConjugate.mem_subdifferential_iff_eval
  | exact _root_.PrimalConjugate.mem_subdifferential_iff_eval (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hfinite := hfinite) (x := x) (g := g)
  | solve | apply _root_.PrimalConjugate.mem_subdifferential_iff_eval <;> assumption
  | solve | symm; apply _root_.PrimalConjugate.mem_subdifferential_iff_eval <;> assumption

#print axioms recovered_16

lemma recovered_17
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ y : E, (f∗) y ≠ ⊥ ∧ (f∗) y < ⊤)
    {x g : E} :
    Module.Dual.eval ℝ E x ∈ subdifferential (conjugate_function f) (toDualMap ℝ E g) ↔
      x ∈ euclideanSubdifferentialAt (fun y : E ↦ ((f∗) y).toReal) g := by
  first
  | exact _root_.PrimalConjugate.eval_mem_iff_euclideanSubdifferentialAt
  | exact _root_.PrimalConjugate.eval_mem_iff_euclideanSubdifferentialAt (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hfinite := hfinite) (x := x) (g := g)
  | solve | apply _root_.PrimalConjugate.eval_mem_iff_euclideanSubdifferentialAt <;> assumption
  | solve | symm; apply _root_.PrimalConjugate.eval_mem_iff_euclideanSubdifferentialAt <;> assumption

#print axioms recovered_17

lemma recovered_18
    (hω : IsBregmanPotentialOn ω C σ)
    (hxk : xk ∈ C ∩ subdifferential_domain ω) :
    (xNext ∈ C ∧
      IsMinOn (mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t) C xNext) ↔
      toDualMap ℝ E (∇ (fun y ↦ (ω y).toReal) xk - t • gradf) ∈
        ∂ₛ (ω + δ_ C)(xNext) := by
  first
  | exact _root_.mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator
  | exact _root_.mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator (hω := hω) (hxk := hxk)
  | solve | apply _root_.mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator <;> assumption
  | solve | symm; apply _root_.mirror_descent_step_isMinOn_iff_dual_mem_subdifferential_add_indicator <;> assumption

#print axioms recovered_18

theorem recovered_19
    (hC_closed : IsClosed C)
    (hω : IsBregmanPotentialOn ω C σ)
    (hxk : xk ∈ C ∩ subdifferential_domain ω) :
    (xNext ∈ C ∧
      IsMinOn (mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t) C xNext) ↔
      xNext =
        ∇ (fun y ↦ ((((ω + δ_ C)∗) y).toReal))
          (∇ (fun y ↦ (ω y).toReal) xk - t • gradf) := by
  first
  | exact _root_.mirror_descent_step_isMinOn_iff_eq_gradient_conjugate_add_indicator
  | exact _root_.mirror_descent_step_isMinOn_iff_eq_gradient_conjugate_add_indicator (hC_closed := hC_closed) (hω := hω) (hxk := hxk)
  | solve | apply _root_.mirror_descent_step_isMinOn_iff_eq_gradient_conjugate_add_indicator <;> assumption
  | solve | symm; apply _root_.mirror_descent_step_isMinOn_iff_eq_gradient_conjugate_add_indicator <;> assumption

#print axioms recovered_19
end


end


end Recovery_F_fbf20a6b0ae9fd828a8c57a0
