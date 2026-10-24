import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_3
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_2
import FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView
import ReasLib.Algebra.Group.BlockUpdate
import ReasLib.Analysis.Convex.SeparableSum
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.InnerProductSpace.Quadratic
import ReasLib.Analysis.Optimization.BlockProximalGradient
import ReasLib.Analysis.Optimization.Proximal
import ReasLib.Topology.Semicontinuity.EReal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6958686d75cd0dc7e5ea09c1

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name











                                                                               

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}

                                                                                                  
  

theorem recovered_0
    (g : (i : ι) → Ei i → EReal)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) (i : ι) :
    x i ∈ effective_domain (g i) := by
  first
  | exact _root_.block_mem_effective_domain_of_mem_separableSum_effective_domain
  | exact _root_.block_mem_effective_domain_of_mem_separableSum_effective_domain (g := g) (hg_proper := hg_proper) (x := x) (hx := hx) (i := i)
  | solve | apply _root_.block_mem_effective_domain_of_mem_separableSum_effective_domain <;> assumption
  | solve | symm; apply _root_.block_mem_effective_domain_of_mem_separableSum_effective_domain <;> assumption

#print axioms recovered_0
alias «block_mem_effective_domain_of_mem_separableSum_effective_domain» := recovered_0
end

                      
section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, TopologicalSpace (Ei i)]

                                                                                                  
                        

lemma recovered_1
    (g : (i : ι) → Ei i → EReal) (i : ι)
    (hg : LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun x : ((j : ι) → Ei j) ↦ g i (x i)) := by
  exact hg.comp (continuous_apply i)
#print axioms recovered_1
alias «coordinate_eval_lowerSemicontinuous» := recovered_1
end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, TopologicalSpace (Ei i)]

                                                                                                
                        

lemma recovered_2
    {κ α : Type*} [TopologicalSpace α] (a : Finset κ) (f : κ → α → EReal)
    (ha : ∀ i ∈ a, LowerSemicontinuous (f i)) :
    LowerSemicontinuous (fun x : α ↦ Finset.sum a (fun i ↦ f i x)) := by
  first
  | exact _root_.lowerSemicontinuous_finset_sum_ereal
  | exact _root_.lowerSemicontinuous_finset_sum_ereal (κ := κ) (α := α) (a := a) (f := f) (ha := ha)
  | solve | apply _root_.lowerSemicontinuous_finset_sum_ereal <;> assumption
  | solve | symm; apply _root_.lowerSemicontinuous_finset_sum_ereal <;> assumption

#print axioms recovered_2
alias «lowerSemicontinuous_finset_sum_ereal» := recovered_2

theorem recovered_3
    (g : (i : ι) → Ei i → EReal)
    (hg_closed : ∀ i, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (separableSum g) := by
  first
  | exact _root_.separableSum_closed
  | exact _root_.separableSum_closed (g := g) (hg_closed := hg_closed)
  | solve | apply _root_.separableSum_closed <;> assumption
  | solve | symm; apply _root_.separableSum_closed <;> assumption

#print axioms recovered_3
alias «separableSum_closed» := recovered_3

instance recovered_4
    (g : (i : ι) → Ei i → EReal) [∀ i, Fact (LowerSemicontinuous (g i))] :
    Fact (LowerSemicontinuous (separableSum g)) :=
  ⟨separableSum_closed g (fun i ↦ (Fact.out : LowerSemicontinuous (g i)))⟩


example : @recovered_4 = (by first | exact @_root_.instFactLowerSemicontinuousSeparableSum | (apply _root_.instFactLowerSemicontinuousSeparableSum <;> assumption) | (intros; apply _root_.instFactLowerSemicontinuousSeparableSum <;> assumption)) := rfl
#print axioms recovered_4
noncomputable abbrev instFactLowerSemicontinuousSeparableSum := @recovered_4
end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, AddCommMonoid (Ei i)] [∀ i, Module ℝ (Ei i)]

                                                                                                
                        

theorem recovered_5
    (g : (i : ι) → Ei i → EReal)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_convex : ∀ i, is_convex_function (g i)) :
    is_convex_function (separableSum g) := by
  first
  | exact _root_.separableSum_convex
  | exact _root_.separableSum_convex (g := g) (hg_proper := hg_proper) (hg_convex := hg_convex)
  | solve | apply _root_.separableSum_convex <;> assumption
  | solve | symm; apply _root_.separableSum_convex <;> assumption

#print axioms recovered_5
alias «separableSum_convex» := recovered_5

instance recovered_6
    (g : (i : ι) → Ei i → EReal)
    [∀ i, IsProperExtendedRealFunction (g i)] [∀ i, Fact (is_convex_function (g i))] :
    Fact (is_convex_function (separableSum g)) :=
  ⟨separableSum_convex g
      (fun i ↦ (inferInstance : IsProperExtendedRealFunction (g i)))
      (fun i ↦ (Fact.out : is_convex_function (g i)))⟩


example : @recovered_6 = (by first | exact @_root_.instFactIsConvexFunctionSeparableSum | (apply _root_.instFactIsConvexFunctionSeparableSum <;> assumption) | (intros; apply _root_.instFactIsConvexFunctionSeparableSum <;> assumption)) := rfl
#print axioms recovered_6
noncomputable abbrev instFactIsConvexFunctionSeparableSum := @recovered_6
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, Zero (Ei i)]

                                                                                             
                                                                      

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddZeroClass (Ei i)]


local instance recovered_7 : DecidableEq ι := Classical.decEq ι

                                                                                                

#print axioms recovered_7

def recovered_8
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) : (i : ι) → Ei i :=
  x + 𝒰[i] d

                                                                                    
                                                                  

example : @recovered_8 = (by first | exact @_root_.block_coordinate_update | (apply _root_.block_coordinate_update <;> assumption) | (intros; apply _root_.block_coordinate_update <;> assumption)) := rfl
#print axioms recovered_8
abbrev block_coordinate_update
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) : (i : ι) → Ei i :=
  x + 𝒰[i] d

                                                                                    
                                                                  

@[simp] theorem recovered_9
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_update x i d i = x i + d := by
  first
  | exact _root_.block_coordinate_update_apply_same
  | exact _root_.block_coordinate_update_apply_same (x := x) (i := i) (d := d)
  | solve | apply _root_.block_coordinate_update_apply_same <;> assumption
  | solve | symm; apply _root_.block_coordinate_update_apply_same <;> assumption

#print axioms recovered_9
alias «block_coordinate_update_apply_same» := recovered_9

@[simp] theorem recovered_10
    (x : (i : ι) → Ei i) {i j : ι} (d : Ei i) (hji : j ≠ i) :
    block_coordinate_update x i d j = x j := by
  first
  | exact _root_.block_coordinate_update_apply_ne
  | exact _root_.block_coordinate_update_apply_ne (x := x) (i := i) (j := j) (d := d) (hji := hji)
  | solve | apply _root_.block_coordinate_update_apply_ne <;> assumption
  | solve | symm; apply _root_.block_coordinate_update_apply_ne <;> assumption

#print axioms recovered_10
alias «block_coordinate_update_apply_ne» := recovered_10

theorem recovered_11
    [DecidableEq ι]
    (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_update x i d =
      Function.update x i (x i + d) := by
  first
  | exact _root_.block_coordinate_update_eq_update
  | exact _root_.block_coordinate_update_eq_update (x := x) (i := i) (d := d)
  | solve | apply _root_.block_coordinate_update_eq_update <;> assumption
  | solve | symm; apply _root_.block_coordinate_update_eq_update <;> assumption

#print axioms recovered_11
alias «block_coordinate_update_eq_update» := recovered_11

def recovered_12 (f : ((i : ι) → Ei i) → EReal)
    (x : (i : ι) → Ei i) (i : ι) : Ei i → ℝ :=
  fun d ↦ (f (block_coordinate_update x i d)).toReal

                                                                                             
                                    
                                                  
                             

example : @recovered_12 = (by first | exact @_root_.block_coordinate_slice | (apply _root_.block_coordinate_slice <;> assumption) | (intros; apply _root_.block_coordinate_slice <;> assumption)) := rfl
#print axioms recovered_12
abbrev block_coordinate_slice (f : ((i : ι) → Ei i) → EReal)
    (x : (i : ι) → Ei i) (i : ι) : Ei i → ℝ :=
  fun d ↦ (f (block_coordinate_update x i d)).toReal

                                                                                             
                                    
                                                  
                             

@[simp] theorem recovered_13
    (f : ((i : ι) → Ei i) → EReal) (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_slice f x i d = (f (block_coordinate_update x i d)).toReal := by
  first
  | exact _root_.block_coordinate_slice_apply
  | exact _root_.block_coordinate_slice_apply (f := f) (x := x) (i := i) (d := d)
  | solve | apply _root_.block_coordinate_slice_apply <;> assumption
  | solve | symm; apply _root_.block_coordinate_slice_apply <;> assumption

#print axioms recovered_13
alias «block_coordinate_slice_apply» := recovered_13
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

                                                                                  

lemma recovered_14
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) (lam : PosReal) :
    IsProperExtendedRealFunction (((lam : EReal) • f)) ∧
      LowerSemicontinuous (((lam : EReal) • f)) ∧
      is_convex_function (((lam : EReal) • f)) := by
  first
  | exact _root_.scaled_function_pcc_of_pos
  | exact _root_.scaled_function_pcc_of_pos (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (lam := lam)
  | solve | apply _root_.scaled_function_pcc_of_pos <;> assumption
  | solve | symm; apply _root_.scaled_function_pcc_of_pos <;> assumption

#print axioms recovered_14
alias «scaled_function_pcc_of_pos» := recovered_14
end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

                                                                                   
                        

def recovered_15
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  let hg_scaled := scaled_function_pcc_of_pos
    (g i) (hg_proper i) (hg_closed i) (hg_convex i) (1 / M)
  Classical.choose <|
    prox_eq_singleton_of_proper_closed_convex
      ((((1 / M : PosReal) : EReal) • g i))
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      (x i - (1 / M : ℝ) • block_gradient i x)

                                                                                                
                                                    

example : @recovered_15 = (by first | exact @_root_.block_partial_prox_grad_point | (apply _root_.block_partial_prox_grad_point <;> assumption) | (intros; apply _root_.block_partial_prox_grad_point <;> assumption)) := rfl
#print axioms recovered_15
abbrev block_partial_prox_grad_point
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  let hg_scaled := scaled_function_pcc_of_pos
    (g i) (hg_proper i) (hg_closed i) (hg_convex i) (1 / M)
  Classical.choose <|
    prox_eq_singleton_of_proper_closed_convex
      ((((1 / M : PosReal) : EReal) • g i))
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      (x i - (1 / M : ℝ) • block_gradient i x)

                                                                                                
                                                    

def recovered_16
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  (M : ℝ) •
    (x i - block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x)

                                                                                          
scoped[Gradient] notation3:max
    "T[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" =>
  fun x i ↦
    block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x

                                                                     
scoped[Gradient] notation3:max
    "T[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" x:arg
      i:arg =>
  block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x

                                                                                      
scoped[Gradient] notation3:max
    "G[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" =>
  fun x i ↦
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x

                                                                     
scoped[Gradient] notation3:max
    "G[" M "; " g ", " block_gradient ", " hg_proper ", " hg_closed ", " hg_convex "]" x:arg
      i:arg =>
  block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x

                                                                                               
                                           
                                                                                    
                          

example : @recovered_16 = (by first | exact @_root_.block_partial_gradient_mapping | (apply _root_.block_partial_gradient_mapping <;> assumption) | (intros; apply _root_.block_partial_gradient_mapping <;> assumption)) := rfl
#print axioms recovered_16
noncomputable abbrev block_partial_gradient_mapping := @recovered_16

@[simp] theorem recovered_17
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x =
      (M : ℝ) •
        (x i -
          block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x) := by
  first
  | exact _root_.block_partial_gradient_mapping_def
  | exact _root_.block_partial_gradient_mapping_def (g := g) (block_gradient := block_gradient) (hg_proper := hg_proper) (hg_closed := hg_closed) (hg_convex := hg_convex) (M := M) (x := x) (i := i)
  | solve | apply _root_.block_partial_gradient_mapping_def <;> assumption
  | solve | symm; apply _root_.block_partial_gradient_mapping_def <;> assumption

#print axioms recovered_17
alias «block_partial_gradient_mapping_def» := recovered_17

theorem recovered_18
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) :
    prox[((((1 / M : PosReal) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x} := by
  first
  | exact _root_.block_partial_prox_grad_point_eq_singleton
  | exact _root_.block_partial_prox_grad_point_eq_singleton (g := g) (block_gradient := block_gradient) (hg_proper := hg_proper) (hg_closed := hg_closed) (hg_convex := hg_convex) (M := M) (i := i) (x := x)
  | solve | apply _root_.block_partial_prox_grad_point_eq_singleton <;> assumption
  | solve | symm; apply _root_.block_partial_prox_grad_point_eq_singleton <;> assumption

#print axioms recovered_18
alias «block_partial_prox_grad_point_eq_singleton» := recovered_18
end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

                                                                                             
                                                                                               
                                                                                              
                                                                                  

                                                                                                 
                                                                                              
                                                            

class recovered_structure_19
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Li : (i : ι) → PosReal) : Prop where
  f_ne_bot (x) : f x ≠ ⊥
  block_g_proper (i) : IsProperExtendedRealFunction (g i)
  block_g_closed (i) : LowerSemicontinuous (g i)
  block_g_convex (i) : is_convex_function (g i)
  f_closed : LowerSemicontinuous f
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain (separableSum g) ⊆ interior (effective_domain f)
  optimal_set_eq :
    XStar =
      unconstrained_problem_solutions
        (composite_model_objective f (separableSum g))
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB
      (Set.range (composite_model_objective f (separableSum g)))
      (FOpt : EReal)
  block_partial_gradient_spec
      (i : ι) {x : (i : ι) → Ei i}
      (hx : x ∈ interior (effective_domain f)) :
      HasFDerivAt (block_coordinate_slice f x i)
        (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0
  block_partial_gradient_lipschitz
      (i : ι) {x : (i : ι) → Ei i} {d : Ei i}
      (hx : x ∈ interior (effective_domain f))
      (hxd : block_coordinate_update x i d ∈ interior (effective_domain f)) :
      ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
        (Li i : ℝ) * ‖d‖

                                                                                               
                                                                                              
                                                                                                
                                                                                               
                                                                                     

                                                                                              
                                                                                  
                                                                                              
                                                                                                
                                                                                                  
                                                                           
                                                                      
                                                                                       
                                                                                           
                  

theorem recovered_structure_equivalence_19 (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal) (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i) (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ) (Li : (i : ι) → PosReal) : recovered_structure_19 (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) ↔ (_root_.IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) := by
  constructor
  · intro h
    exact {
      f_ne_bot := h.f_ne_bot,
      block_g_proper := h.block_g_proper,
      block_g_closed := h.block_g_closed,
      block_g_convex := h.block_g_convex,
      f_closed := h.f_closed,
      g_effective_domain_subset_interior_f_effective_domain := h.g_effective_domain_subset_interior_f_effective_domain,
      optimal_set_eq := h.optimal_set_eq,
      optimal_set_nonempty := h.optimal_set_nonempty,
      optimal_value_isGLB := h.optimal_value_isGLB,
      block_partial_gradient_spec := h.block_partial_gradient_spec,
      block_partial_gradient_lipschitz := h.block_partial_gradient_lipschitz }
  · intro h
    exact {
      f_ne_bot := h.f_ne_bot,
      block_g_proper := h.block_g_proper,
      block_g_closed := h.block_g_closed,
      block_g_convex := h.block_g_convex,
      f_closed := h.f_closed,
      g_effective_domain_subset_interior_f_effective_domain := h.g_effective_domain_subset_interior_f_effective_domain,
      optimal_set_eq := h.optimal_set_eq,
      optimal_set_nonempty := h.optimal_set_nonempty,
      optimal_value_isGLB := h.optimal_value_isGLB,
      block_partial_gradient_spec := h.block_partial_gradient_spec,
      block_partial_gradient_lipschitz := h.block_partial_gradient_lipschitz }
#print axioms recovered_structure_equivalence_19

class recovered_structure_20
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Lf : NNReal) (Li : (i : ι) → PosReal) : Prop
    extends IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li where
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  f_toReal_smooth_on_interior_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf

                                                                                               
         

theorem recovered_structure_equivalence_20 (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal) (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i) (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ) (Lf : NNReal) (Li : (i : ι) → PosReal) : recovered_structure_20 (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) ↔ (_root_.BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) := by
  constructor
  · intro h
    exact {
      toIsBlockProximalGradientProblem := h.toIsBlockProximalGradientProblem,
      f_effective_domain_convex := h.f_effective_domain_convex,
      f_toReal_smooth_on_interior_effective_domain := h.f_toReal_smooth_on_interior_effective_domain }
  · intro h
    exact {
      toIsBlockProximalGradientProblem := h.toIsBlockProximalGradientProblem,
      f_effective_domain_convex := h.f_effective_domain_convex,
      f_toReal_smooth_on_interior_effective_domain := h.f_toReal_smooth_on_interior_effective_domain }
#print axioms recovered_structure_equivalence_20

instance recovered_21
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
  h.toIsBlockProximalGradientProblem


example : @recovered_21 = (by first | exact @_root_.instIsBlockProximalGradientProblemOfBlockProximalGradientAssumptions | (apply _root_.instIsBlockProximalGradientProblemOfBlockProximalGradientAssumptions <;> assumption) | (intros; apply _root_.instIsBlockProximalGradientProblemOfBlockProximalGradientAssumptions <;> assumption)) := rfl
#print axioms recovered_21
noncomputable abbrev instIsBlockProximalGradientProblemOfBlockProximalGradientAssumptions := @recovered_21
namespace IsBlockProximalGradientProblem

                                                                                                  
  

abbrev recovered_22
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_prox_grad_point
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

                                                                                                  
  

example : @IsBlockProximalGradientProblem.recovered_22 = (by first | exact @_root_.IsBlockProximalGradientProblem.prox_point | (apply _root_.IsBlockProximalGradientProblem.prox_point <;> assumption) | (intros; apply _root_.IsBlockProximalGradientProblem.prox_point <;> assumption)) := rfl
#print axioms IsBlockProximalGradientProblem.recovered_22
abbrev prox_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_prox_grad_point
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

                                                                                                  
  

abbrev recovered_23
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_gradient_mapping
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

                                                                                
                          

example : @IsBlockProximalGradientProblem.recovered_23 = (by first | exact @_root_.IsBlockProximalGradientProblem.gradient_mapping | (apply _root_.IsBlockProximalGradientProblem.gradient_mapping <;> assumption) | (intros; apply _root_.IsBlockProximalGradientProblem.gradient_mapping <;> assumption)) := rfl
#print axioms IsBlockProximalGradientProblem.recovered_23
abbrev gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_gradient_mapping
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

                                                                                
                          

@[simp] theorem recovered_24
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    h.gradient_mapping M i x = (M : ℝ) • (x i - h.prox_point M i x) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.gradient_mapping_def
  | exact _root_.IsBlockProximalGradientProblem.gradient_mapping_def (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (M := M) (x := x) (i := i)
  | solve | apply _root_.IsBlockProximalGradientProblem.gradient_mapping_def <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.gradient_mapping_def <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_24
alias «gradient_mapping_def» := IsBlockProximalGradientProblem.recovered_24

theorem recovered_25
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    prox[((((1 / M : PosReal) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {h.prox_point M i x} := by
  first
  | exact _root_.IsBlockProximalGradientProblem.prox_point_eq_singleton
  | exact _root_.IsBlockProximalGradientProblem.prox_point_eq_singleton (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (M := M) (i := i) (x := x)
  | solve | apply _root_.IsBlockProximalGradientProblem.prox_point_eq_singleton <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.prox_point_eq_singleton <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_25
alias «prox_point_eq_singleton» := IsBlockProximalGradientProblem.recovered_25

theorem recovered_26
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    h.prox_point M i x ∈ effective_domain (g i) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.prox_point_mem_effective_domain
  | exact _root_.IsBlockProximalGradientProblem.prox_point_mem_effective_domain (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (M := M) (i := i) (x := x)
  | solve | apply _root_.IsBlockProximalGradientProblem.prox_point_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.prox_point_mem_effective_domain <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_26
alias «prox_point_mem_effective_domain» := IsBlockProximalGradientProblem.recovered_26

theorem recovered_27
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : PosReal) (x : effective_domain (separableSum g)) (i : ι) [ProperSpace (Ei i)] :
    let x' : (j : ι) → Ei j := x.1
    block_coordinate_update x' i (h.prox_point M i x' - x' i) ∈
      effective_domain (separableSum g) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.block_coordinate_update_prox_point_mem_effective_domain
  | exact _root_.IsBlockProximalGradientProblem.block_coordinate_update_prox_point_mem_effective_domain (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (M := M) (x := x) (i := i)
  | solve | apply _root_.IsBlockProximalGradientProblem.block_coordinate_update_prox_point_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.block_coordinate_update_prox_point_mem_effective_domain <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_27
alias «block_coordinate_update_prox_point_mem_effective_domain» := IsBlockProximalGradientProblem.recovered_27
set_option quotPrecheck false in
scoped[Gradient] notation:max "T[" M "; " h "]" =>
  fun x i ↦ IsBlockProximalGradientProblem.prox_point h M i x

                                                                          
set_option quotPrecheck false in
scoped[Gradient] notation:max "T[" M "; " h "]" x:arg i:arg =>
  IsBlockProximalGradientProblem.prox_point h M i x

                                                                                               
                       
set_option quotPrecheck false in
scoped[Gradient] notation:max "G[" M "; " h "]" =>
  fun x i ↦ IsBlockProximalGradientProblem.gradient_mapping h M i x

                                                                          
set_option quotPrecheck false in
scoped[Gradient] notation:max "G[" M "; " h "]" x:arg i:arg =>
  IsBlockProximalGradientProblem.gradient_mapping h M i x

                                                                                             
                                                      
                                                                                            
                                                                                            

theorem recovered_28
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] {x : (i : ι) → Ei i}
    (hx : x ∈ interior (effective_domain f)) :
    HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0 := by
  first
  | exact _root_.IsBlockProximalGradientProblem.block_partial_gradient_hasGradientAt
  | exact _root_.IsBlockProximalGradientProblem.block_partial_gradient_hasGradientAt (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (i := i) (x := x) (hx := hx)
  | solve | apply _root_.IsBlockProximalGradientProblem.block_partial_gradient_hasGradientAt <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.block_partial_gradient_hasGradientAt <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_28
alias «block_partial_gradient_hasGradientAt» := IsBlockProximalGradientProblem.recovered_28

theorem recovered_29
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    (effective_domain f).Nonempty := by
  first
  | exact _root_.IsBlockProximalGradientProblem.f_effective_domain_nonempty
  | exact _root_.IsBlockProximalGradientProblem.f_effective_domain_nonempty (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h)
  | solve | apply _root_.IsBlockProximalGradientProblem.f_effective_domain_nonempty <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.f_effective_domain_nonempty <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_29
alias «f_effective_domain_nonempty» := IsBlockProximalGradientProblem.recovered_29

theorem recovered_30
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) :
    x ∈ interior (effective_domain f) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain
  | exact _root_.IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (x := x) (hx := hx)
  | solve | apply _root_.IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.mem_interior_effective_domain_of_mem_g_effective_domain <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_30
alias «mem_interior_effective_domain_of_mem_g_effective_domain» := IsBlockProximalGradientProblem.recovered_30

def recovered_31
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) : interior (effective_domain f) :=
  ⟨x, h.mem_interior_effective_domain_of_mem_g_effective_domain x.2⟩

                                                            
                                                        

example : @IsBlockProximalGradientProblem.recovered_31 = (by first | exact @_root_.IsBlockProximalGradientProblem.interior_effective_domain_point | (apply _root_.IsBlockProximalGradientProblem.interior_effective_domain_point <;> assumption) | (intros; apply _root_.IsBlockProximalGradientProblem.interior_effective_domain_point <;> assumption)) := rfl
#print axioms IsBlockProximalGradientProblem.recovered_31
abbrev interior_effective_domain_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) : interior (effective_domain f) :=
  ⟨x, h.mem_interior_effective_domain_of_mem_g_effective_domain x.2⟩

                                                            
                                                        

@[simp] theorem recovered_32
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) :
    ((h.interior_effective_domain_point x : interior (effective_domain f)) :
        ((i : ι) → Ei i)) = x := by
  first
  | exact _root_.IsBlockProximalGradientProblem.interior_effective_domain_point_coe
  | exact _root_.IsBlockProximalGradientProblem.interior_effective_domain_point_coe (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h) (x := x)
  | solve | apply _root_.IsBlockProximalGradientProblem.interior_effective_domain_point_coe <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.interior_effective_domain_point_coe <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_32
alias «interior_effective_domain_point_coe» := IsBlockProximalGradientProblem.recovered_32

theorem recovered_33
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.IsBlockProximalGradientProblem.f_proper
  | exact _root_.IsBlockProximalGradientProblem.f_proper (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Li := Li) (h := h)
  | solve | apply _root_.IsBlockProximalGradientProblem.f_proper <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.f_proper <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_33
alias «f_proper» := IsBlockProximalGradientProblem.recovered_33

instance recovered_34
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    IsProperExtendedRealFunction f :=
  h.f_proper


example : @IsBlockProximalGradientProblem.recovered_34 = (by first | exact @_root_.IsBlockProximalGradientProblem.instIsProperExtendedRealFunctionOfIsBlockProximalGradientProblem | (apply _root_.IsBlockProximalGradientProblem.instIsProperExtendedRealFunctionOfIsBlockProximalGradientProblem <;> assumption) | (intros; apply _root_.IsBlockProximalGradientProblem.instIsProperExtendedRealFunctionOfIsBlockProximalGradientProblem <;> assumption)) := rfl
#print axioms IsBlockProximalGradientProblem.recovered_34
noncomputable abbrev instIsProperExtendedRealFunctionOfIsBlockProximalGradientProblem := @IsBlockProximalGradientProblem.recovered_34
end IsBlockProximalGradientProblem

namespace BlockProximalGradientAssumptions

                                                                                           
                                                                 
                       
                                                                                           
                                                                                             

theorem recovered_35
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsCompositeSmoothMinimizationProblem
      f (separableSum g) XStar FOpt Lf := by
  first
  | exact _root_.BlockProximalGradientAssumptions.toIsCompositeSmoothMinimizationProblem
  | exact _root_.BlockProximalGradientAssumptions.toIsCompositeSmoothMinimizationProblem (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.toIsCompositeSmoothMinimizationProblem <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.toIsCompositeSmoothMinimizationProblem <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_35
alias «toIsCompositeSmoothMinimizationProblem» := BlockProximalGradientAssumptions.recovered_35

theorem recovered_36
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.separableSum_proper
  | exact _root_.BlockProximalGradientAssumptions.separableSum_proper (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.separableSum_proper <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.separableSum_proper <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_36
alias «separableSum_proper» := BlockProximalGradientAssumptions.recovered_36

instance recovered_37
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) :=
  h.separableSum_proper

                                                                                     

example : @BlockProximalGradientAssumptions.recovered_37 = (by first | exact @_root_.BlockProximalGradientAssumptions.instProperSeparableSum | (apply _root_.BlockProximalGradientAssumptions.instProperSeparableSum <;> assumption) | (intros; apply _root_.BlockProximalGradientAssumptions.instProperSeparableSum <;> assumption)) := rfl
#print axioms BlockProximalGradientAssumptions.recovered_37
noncomputable abbrev instIsProperExtendedRealFunctionSeparableSumOfBlockProximalGradientAssumptions := @BlockProximalGradientAssumptions.recovered_37

theorem recovered_38
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    LowerSemicontinuous (separableSum g) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.separableSum_closed
  | exact _root_.BlockProximalGradientAssumptions.separableSum_closed (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.separableSum_closed <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.separableSum_closed <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_38
alias «separableSum_closed» := BlockProximalGradientAssumptions.recovered_38

instance recovered_39
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (separableSum g)) :=
  ⟨h.separableSum_closed⟩

                                                                       

example : @BlockProximalGradientAssumptions.recovered_39 = (by first | exact @_root_.BlockProximalGradientAssumptions.instFactLowerSemicontinuousSeparableSum | (apply _root_.BlockProximalGradientAssumptions.instFactLowerSemicontinuousSeparableSum <;> assumption) | (intros; apply _root_.BlockProximalGradientAssumptions.instFactLowerSemicontinuousSeparableSum <;> assumption)) := rfl
#print axioms BlockProximalGradientAssumptions.recovered_39
noncomputable abbrev instFactLowerSemicontinuousSeparableSumOfBlockProximalGradientAssumptions := @BlockProximalGradientAssumptions.recovered_39

theorem recovered_40
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    is_convex_function (separableSum g) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.separableSum_convex
  | exact _root_.BlockProximalGradientAssumptions.separableSum_convex (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.separableSum_convex <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.separableSum_convex <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_40
alias «separableSum_convex» := BlockProximalGradientAssumptions.recovered_40

instance recovered_41
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (is_convex_function (separableSum g)) :=
  ⟨h.separableSum_convex⟩

                                                                                             
               

example : @BlockProximalGradientAssumptions.recovered_41 = (by first | exact @_root_.BlockProximalGradientAssumptions.instFactIsConvexFunctionSeparableSumOfBlockProximalGradientAssumptions | (apply _root_.BlockProximalGradientAssumptions.instFactIsConvexFunctionSeparableSumOfBlockProximalGradientAssumptions <;> assumption) | (intros; apply _root_.BlockProximalGradientAssumptions.instFactIsConvexFunctionSeparableSumOfBlockProximalGradientAssumptions <;> assumption)) := rfl
#print axioms BlockProximalGradientAssumptions.recovered_41
noncomputable abbrev instFactIsConvexFunctionSeparableSumOfBlockProximalGradientAssumptions := @BlockProximalGradientAssumptions.recovered_41

theorem recovered_42
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (PiLp.separableSum g) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.piLp_separableSum_proper
  | exact _root_.BlockProximalGradientAssumptions.piLp_separableSum_proper (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.piLp_separableSum_proper <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.piLp_separableSum_proper <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_42
alias «piLp_separableSum_proper» := BlockProximalGradientAssumptions.recovered_42

theorem recovered_43
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (PiLp.separableSum g)) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.piLp_separableSum_closed
  | exact _root_.BlockProximalGradientAssumptions.piLp_separableSum_closed (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.piLp_separableSum_closed <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.piLp_separableSum_closed <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_43
alias «piLp_separableSum_closed» := BlockProximalGradientAssumptions.recovered_43

theorem recovered_44
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (is_convex_function (PiLp.separableSum g)) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.piLp_separableSum_convex
  | exact _root_.BlockProximalGradientAssumptions.piLp_separableSum_convex (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.piLp_separableSum_convex <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.piLp_separableSum_convex <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_44
alias «piLp_separableSum_convex» := BlockProximalGradientAssumptions.recovered_44

abbrev recovered_45
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : PosReal) : PiLp 2 Ei → PiLp 2 Ei :=
  let _ : IsProperExtendedRealFunction (PiLp.separableSum g) := h.piLp_separableSum_proper
  let _ : Fact (LowerSemicontinuous (PiLp.separableSum g)) := h.piLp_separableSum_closed
  let _ : Fact (is_convex_function (PiLp.separableSum g)) := h.piLp_separableSum_convex
  prox_gradient_operator (fun z ↦ (f z).toReal) (PiLp.separableSum g) L

                                                                                          
                                                                    
                                  

example : @BlockProximalGradientAssumptions.recovered_45 = (by first | exact @_root_.BlockProximalGradientAssumptions.aggregate_prox_grad_operator | (apply _root_.BlockProximalGradientAssumptions.aggregate_prox_grad_operator <;> assumption) | (intros; apply _root_.BlockProximalGradientAssumptions.aggregate_prox_grad_operator <;> assumption)) := rfl
#print axioms BlockProximalGradientAssumptions.recovered_45
abbrev aggregate_prox_grad_operator
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : PosReal) : PiLp 2 Ei → PiLp 2 Ei :=
  let _ : IsProperExtendedRealFunction (PiLp.separableSum g) := h.piLp_separableSum_proper
  let _ : Fact (LowerSemicontinuous (PiLp.separableSum g)) := h.piLp_separableSum_closed
  let _ : Fact (is_convex_function (PiLp.separableSum g)) := h.piLp_separableSum_convex
  prox_gradient_operator (fun z ↦ (f z).toReal) (PiLp.separableSum g) L

                                                                                          
                                                                    
                                  

abbrev recovered_46
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : PosReal) : PiLp 2 Ei → PiLp 2 Ei :=
  let _ : IsProperExtendedRealFunction (PiLp.separableSum g) := h.piLp_separableSum_proper
  let _ : Fact (LowerSemicontinuous (PiLp.separableSum g)) := h.piLp_separableSum_closed
  let _ : Fact (is_convex_function (PiLp.separableSum g)) := h.piLp_separableSum_convex
  prox_gradient_mapping (fun z ↦ (f z).toReal) (PiLp.separableSum g) L

                                                                                               
                                                            
                                                                                                  
                                                                   

example : @BlockProximalGradientAssumptions.recovered_46 = (by first | exact @_root_.BlockProximalGradientAssumptions.aggregate_gradient_mapping | (apply _root_.BlockProximalGradientAssumptions.aggregate_gradient_mapping <;> assumption) | (intros; apply _root_.BlockProximalGradientAssumptions.aggregate_gradient_mapping <;> assumption)) := rfl
#print axioms BlockProximalGradientAssumptions.recovered_46
abbrev aggregate_gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : PosReal) : PiLp 2 Ei → PiLp 2 Ei :=
  let _ : IsProperExtendedRealFunction (PiLp.separableSum g) := h.piLp_separableSum_proper
  let _ : Fact (LowerSemicontinuous (PiLp.separableSum g)) := h.piLp_separableSum_closed
  let _ : Fact (is_convex_function (PiLp.separableSum g)) := h.piLp_separableSum_convex
  prox_gradient_mapping (fun z ↦ (f z).toReal) (PiLp.separableSum g) L

                                                                                               
                                                            
                                                                                                  
                                                                   

theorem recovered_47
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f)) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.f_toReal_differentiableOn_interior_effective_domain
  | exact _root_.BlockProximalGradientAssumptions.f_toReal_differentiableOn_interior_effective_domain (f := f) (g := g) (block_gradient := block_gradient) (XStar := XStar) (FOpt := FOpt) (Lf := Lf) (Li := Li) (h := h)
  | solve | apply _root_.BlockProximalGradientAssumptions.f_toReal_differentiableOn_interior_effective_domain <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.f_toReal_differentiableOn_interior_effective_domain <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_47
alias «f_toReal_differentiableOn_interior_effective_domain» := BlockProximalGradientAssumptions.recovered_47
end BlockProximalGradientAssumptions

end


end


end Recovery_F_6958686d75cd0dc7e5ea09c1
