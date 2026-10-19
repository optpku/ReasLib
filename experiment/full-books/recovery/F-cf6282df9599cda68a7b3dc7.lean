import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_cf6282df9599cda68a7b3dc7









                                                                               

noncomputable section

universe u

open scoped BigOperators

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                
                                                                                    
                                                                                          
                      

                                                                
                                                                                                 
                                                                                             
                                                                                                   
                                                                                                  
                                                             

                                              
                                                                                                  

def recovered_0
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  fun y ↦ -((f∗) (∑ i : Fin p, y i)) - ∑ i : Fin p, ((g i)∗) (-y i)

                                                                         
                                     

example : @recovered_0 = @_root_.dual_block_proximal_gradient_dual_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (y : Fin p → E) :
    dual_block_proximal_gradient_dual_objective f g y =
      -((f∗) (∑ i : Fin p, y i)) - ∑ i : Fin p, ((g i)∗) (-y i) := by
  first
  | exact _root_.dual_block_proximal_gradient_dual_objective_apply
  | exact _root_.dual_block_proximal_gradient_dual_objective_apply (p := p) (f := f) (g := g) (y := y)
  | solve | apply _root_.dual_block_proximal_gradient_dual_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) : EReal :=
  sSup (Set.range (dual_block_proximal_gradient_dual_objective f g))

                                                                                                   

example : @recovered_2 = @_root_.dual_block_proximal_gradient_dual_problem_value := rfl
#print axioms recovered_2

theorem recovered_3
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) :
    dual_block_proximal_gradient_dual_problem_value f g =
      sSup (Set.range (dual_block_proximal_gradient_dual_objective f g)) := by
  first
  | exact _root_.dual_block_proximal_gradient_dual_problem_value_eq_sSup
  | exact _root_.dual_block_proximal_gradient_dual_problem_value_eq_sSup (p := p) (f := f) (g := g)
  | solve | apply _root_.dual_block_proximal_gradient_dual_problem_value_eq_sSup <;> assumption

#print axioms recovered_3

def recovered_4
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) : Set (Fin p → E) :=
  {yStar | IsMaxOn (dual_block_proximal_gradient_dual_objective f g) Set.univ yStar}


example : @recovered_4 = @_root_.dual_block_proximal_gradient_dual_optimal_set := rfl
#print axioms recovered_4
end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                      
                                                                                       
                                                                                                 
       

@[simp] theorem recovered_5
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (yStar : Fin p → E) :
    yStar ∈ Λ*(f, g) ↔
      IsMaxOn (q(f, g)) Set.univ yStar := by
  first
  | exact _root_.mem_dual_block_proximal_gradient_dual_optimal_set
  | exact _root_.mem_dual_block_proximal_gradient_dual_optimal_set (p := p) (f := f) (g := g) (yStar := yStar)
  | solve | apply _root_.mem_dual_block_proximal_gradient_dual_optimal_set <;> assumption

#print axioms recovered_5

theorem recovered_6
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    {yStar : Fin p → E} (hyStar : yStar ∈ Λ*(f, g)) :
    q(f, g) yStar = q_opt(f, g) := by
  first
  | exact _root_.dual_objective_eq_of_mem_optimal_set
  | exact _root_.dual_objective_eq_of_mem_optimal_set (p := p) (f := f) (g := g) (yStar := yStar) (hyStar := hyStar)
  | solve | apply _root_.dual_objective_eq_of_mem_optimal_set <;> assumption

#print axioms recovered_6

theorem recovered_7
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    {yBar yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (hyBar_finite : yBar ∈ finite_domain (q(f, g))) :
    (q_opt(f, g) - q(f, g) yBar).toReal =
      EReal.toReal (q_opt(f, g)) - (q(f, g) yBar).toReal := by
  first
  | exact _root_.dual_gap_toReal_eq_of_mem_finite_domain
  | exact _root_.dual_gap_toReal_eq_of_mem_finite_domain (p := p) (f := f) (g := g) (yBar := yBar) (yStar := yStar) (hyStar := hyStar) (hyStar_finite := hyStar_finite) (hyBar_finite := hyBar_finite)
  | solve | apply _root_.dual_gap_toReal_eq_of_mem_finite_domain <;> assumption

#print axioms recovered_7

theorem recovered_8
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (v : Fin p → E) :
    q(f, g) v ≤ q_opt(f, g) := by
  first
  | exact _root_.dual_objective_le_dual_problem_value
  | exact _root_.dual_objective_le_dual_problem_value (p := p) (f := f) (g := g) (v := v)
  | solve | apply _root_.dual_objective_le_dual_problem_value <;> assumption

#print axioms recovered_8
section

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
                                                                                                 
                                                                              

theorem recovered_9
    {p : ℕ} (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) (-y) :
        Module.Dual ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))) =
      (((LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
          (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))).comp
        (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)).toLinearMap) :
          Module.Dual ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))) := by
  first
  | exact _root_.toDualMap_neg_eq_lsum_comp_continuousLinearEquiv
  | exact _root_.toDualMap_neg_eq_lsum_comp_continuousLinearEquiv (p := p) (y := y)
  | solve | apply _root_.toDualMap_neg_eq_lsum_comp_continuousLinearEquiv <;> assumption

#print axioms recovered_9
omit [FiniteDimensional ℝ E] in
                                                                                              
                                                                                                   
  

theorem recovered_10
    {p : ℕ} (g : Fin p → E → EReal)
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    conjugate_function (PiLp.separableSum g)
      ((((LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
          (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))).comp
        (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)).toLinearMap) :
          Module.Dual ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)))) =
      conjugate_function (fun z : Fin p → E ↦ ∑ i : Fin p, g i (z i))
        (LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
          (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))) := by
  first
  | exact _root_.conjugate_function_separableSum_eq_conjugate_function_coordinate_sum
  | exact _root_.conjugate_function_separableSum_eq_conjugate_function_coordinate_sum (p := p) (g := g) (y := y)
  | solve | apply _root_.conjugate_function_separableSum_eq_conjugate_function_coordinate_sum <;> assumption

#print axioms recovered_10
omit [FiniteDimensional ℝ E] in
                                                                                               
                             

theorem recovered_11
    {p : ℕ} (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    ((PiLp.separableSum g)∗) (-y) =
      ∑ i : Fin p, ((g i)∗) (-y i) := by
  first
  | exact _root_.conjugate_function_primal_separableSum_neg_eq_sum
  | exact _root_.conjugate_function_primal_separableSum_neg_eq_sum (p := p) (g := g) (hg_proper := hg_proper) (y := y)
  | solve | apply _root_.conjugate_function_primal_separableSum_neg_eq_sum <;> assumption

#print axioms recovered_11

theorem recovered_12
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f
      (PiLp.separableSum g) (dual_block_duplication E p) y =
      q(f, g) y := by
  first
  | exact _root_.lagrange_dual_objective_primal_eq_dual_objective
  | exact _root_.lagrange_dual_objective_primal_eq_dual_objective (p := p) (f := f) (g := g) (hg_proper := hg_proper) (y := y)
  | solve | apply _root_.lagrange_dual_objective_primal_eq_dual_objective <;> assumption

#print axioms recovered_12
end

end


end


end Recovery_F_cf6282df9599cda68a7b3dc7
