import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_14
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_17
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c3e0f84c010390eaa35c603f

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name










noncomputable section

open scoped Gradient

universe u

section

variable {E : Type u} {p : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace DualBlockMinimizationView

section

variable {E : Type u} {p : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                                   

abbrev recovered_0 (f : E → EReal) : (Fin p → E) → EReal :=
  fun w ↦ (f∗) (∑ i : Fin p, w i)

                                                                                        
                    

example : @DualBlockMinimizationView.recovered_0 = (by first | exact @_root_.DualBlockMinimizationView.smoothTerm | (apply _root_.DualBlockMinimizationView.smoothTerm <;> assumption) | (intros; apply _root_.DualBlockMinimizationView.smoothTerm <;> assumption)) := rfl
#print axioms DualBlockMinimizationView.recovered_0
abbrev smoothTerm (f : E → EReal) : (Fin p → E) → EReal :=
  fun w ↦ (f∗) (∑ i : Fin p, w i)

                                                                                        
                    

abbrev recovered_1 (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  separableSum (fun i z ↦ ((g i)∗) (-z))

                                                                                         
                    

example : @DualBlockMinimizationView.recovered_1 = (by first | exact @_root_.DualBlockMinimizationView.regularizer | (apply _root_.DualBlockMinimizationView.regularizer <;> assumption) | (intros; apply _root_.DualBlockMinimizationView.regularizer <;> assumption)) := rfl
#print axioms DualBlockMinimizationView.recovered_1
abbrev regularizer (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  separableSum (fun i z ↦ ((g i)∗) (-z))

                                                                                         
                    

abbrev recovered_2 (f : E → EReal) (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  composite_model_objective (smoothTerm f) (regularizer g)


example : @DualBlockMinimizationView.recovered_2 = (by first | exact @_root_.DualBlockMinimizationView.objective | (apply _root_.DualBlockMinimizationView.objective <;> assumption) | (intros; apply _root_.DualBlockMinimizationView.objective <;> assumption)) := rfl
#print axioms DualBlockMinimizationView.recovered_2
abbrev objective (f : E → EReal) (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  composite_model_objective (smoothTerm f) (regularizer g)


@[simp] lemma recovered_3
    (f : E → EReal) (v : Fin p → E) :
    smoothTerm f v = (f∗) (∑ i : Fin p, v i) := by
  first
  | exact _root_.DualBlockMinimizationView.smoothTerm_apply
  | exact _root_.DualBlockMinimizationView.smoothTerm_apply (f := f) (v := v)
  | solve | apply _root_.DualBlockMinimizationView.smoothTerm_apply <;> assumption
  | solve | symm; apply _root_.DualBlockMinimizationView.smoothTerm_apply <;> assumption

#print axioms DualBlockMinimizationView.recovered_3
alias «smoothTerm_apply» := DualBlockMinimizationView.recovered_3

@[simp] lemma recovered_4
    (g : Fin p → E → EReal) (v : Fin p → E) :
    regularizer g v = ∑ i : Fin p, ((g i)∗) (-v i) := by
  first
  | exact _root_.DualBlockMinimizationView.regularizer_apply
  | exact _root_.DualBlockMinimizationView.regularizer_apply (g := g) (v := v)
  | solve | apply _root_.DualBlockMinimizationView.regularizer_apply <;> assumption
  | solve | symm; apply _root_.DualBlockMinimizationView.regularizer_apply <;> assumption

#print axioms DualBlockMinimizationView.recovered_4
alias «regularizer_apply» := DualBlockMinimizationView.recovered_4

@[simp] lemma recovered_5
    (f : E → EReal) (g : Fin p → E → EReal) (v : Fin p → E) :
    objective f g v = smoothTerm f v + regularizer g v := by
  first
  | exact _root_.DualBlockMinimizationView.objective_apply
  | exact _root_.DualBlockMinimizationView.objective_apply (f := f) (g := g) (v := v)
  | solve | apply _root_.DualBlockMinimizationView.objective_apply <;> assumption
  | solve | symm; apply _root_.DualBlockMinimizationView.objective_apply <;> assumption

#print axioms DualBlockMinimizationView.recovered_5
alias «objective_apply» := DualBlockMinimizationView.recovered_5
end

end DualBlockMinimizationView

                                                                                            
                                                                        

lemma recovered_6
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (v : Fin p → E) :
    DualBlockMinimizationView.objective f g v =
      - q(f, g) v := by
  first
  | exact _root_.dual_block_dual_minimization_view_apply
  | exact _root_.dual_block_dual_minimization_view_apply (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (v := v)
  | solve | apply _root_.dual_block_dual_minimization_view_apply <;> assumption
  | solve | symm; apply _root_.dual_block_dual_minimization_view_apply <;> assumption

#print axioms recovered_6
alias «dual_block_dual_minimization_view_apply» := recovered_6

lemma recovered_7
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {yBar yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (hyBar_finite : yBar ∈ finite_domain (q(f, g))) :
    (DualBlockMinimizationView.objective f g yBar).toReal -
        (-EReal.toReal (q_opt(f, g))) =
      (q_opt(f, g) - q(f, g) yBar).toReal := by
  first
  | exact _root_.dual_block_minimization_view_gap_toReal_eq_dual_gap
  | exact _root_.dual_block_minimization_view_gap_toReal_eq_dual_gap (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (yBar := yBar) (yStar := yStar) (hyStar := hyStar) (hyStar_finite := hyStar_finite) (hyBar_finite := hyBar_finite)
  | solve | apply _root_.dual_block_minimization_view_gap_toReal_eq_dual_gap <;> assumption
  | solve | symm; apply _root_.dual_block_minimization_view_gap_toReal_eq_dual_gap <;> assumption

#print axioms recovered_7
alias «dual_block_minimization_view_gap_toReal_eq_dual_gap» := recovered_7
namespace DualBlockMinimizationView

                                                                                               
                                                                                               

theorem recovered_8
    (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {v : Fin p → E} :
    v ∈ effective_domain (regularizer g) ↔
      ∀ i : Fin p, v i ∈ effective_domain (fun z : E ↦ ((g i)∗) (-z)) := by
  first
  | exact _root_.DualBlockMinimizationView.mem_effective_domain_regularizer_iff
  | exact _root_.DualBlockMinimizationView.mem_effective_domain_regularizer_iff (g := g) (hg_proper := hg_proper) (v := v)
  | solve | apply _root_.DualBlockMinimizationView.mem_effective_domain_regularizer_iff <;> assumption
  | solve | symm; apply _root_.DualBlockMinimizationView.mem_effective_domain_regularizer_iff <;> assumption

#print axioms DualBlockMinimizationView.recovered_8
alias «mem_effective_domain_regularizer_iff» := DualBlockMinimizationView.recovered_8
end DualBlockMinimizationView

                                                                                              
                                                                                            
          

lemma recovered_9
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {v : Fin p → E}
    (hsmooth : (∑ i : Fin p, v i) ∈ effective_domain (fun z : E ↦ (f∗) z))
    (hv : ∀ i : Fin p, v i ∈ effective_domain (fun z : E ↦ ((g i)∗) (-z))) :
    v ∈ finite_domain (q(f, g)) := by
  first
  | exact _root_.dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain
  | exact _root_.dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (v := v) (hsmooth := hsmooth) (hv := hv)
  | solve | apply _root_.dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain <;> assumption

#print axioms recovered_9
alias «dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain» := recovered_9

lemma recovered_10
    [FiniteDimensional ℝ E]
    (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {v : Fin p → E}
    (hv : ∀ i : Fin p, v i ∈ effective_domain (fun z : E ↦ ((g i)∗) (-z))) :
    v ∈ finite_domain (q(f, g)) := by
  first
  | exact _root_.dual_value_mem_finite_domain_of_coordinatewise_dual_term
  | exact _root_.dual_value_mem_finite_domain_of_coordinatewise_dual_term (σ := σ) (f := f) (g := g) (h_problem := h_problem) (v := v) (hv := hv)
  | solve | apply _root_.dual_value_mem_finite_domain_of_coordinatewise_dual_term <;> assumption
  | solve | symm; apply _root_.dual_value_mem_finite_domain_of_coordinatewise_dual_term <;> assumption

#print axioms recovered_10
alias «dual_value_mem_finite_domain_of_coordinatewise_dual_term» := recovered_10

lemma recovered_11
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {v : Fin p → E} (hv : v ∈ finite_domain (q(f, g))) (i : Fin p) :
    v i ∈ effective_domain (fun z : E ↦ ((g i)∗) (-z)) := by
  first
  | exact _root_.block_dual_term_mem_effective_domain_of_mem_finite_domain
  | exact _root_.block_dual_term_mem_effective_domain_of_mem_finite_domain (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (v := v) (hv := hv) (i := i)
  | solve | apply _root_.block_dual_term_mem_effective_domain_of_mem_finite_domain <;> assumption
  | solve | symm; apply _root_.block_dual_term_mem_effective_domain_of_mem_finite_domain <;> assumption

#print axioms recovered_11
alias «block_dual_term_mem_effective_domain_of_mem_finite_domain» := recovered_11

lemma recovered_12
    (f : E → EReal) (g : Fin p → E → EReal)
    (y0 : Fin p → E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (hy0_finite : y0 ∈ finite_domain (q(f, g))) :
    y0 ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
  first
  | exact _root_.initial_dual_point_mem_effective_domain_minimization_view
  | exact _root_.initial_dual_point_mem_effective_domain_minimization_view (f := f) (g := g) (y0 := y0) (hf_proper := hf_proper) (hg_proper := hg_proper) (hy0_finite := hy0_finite)
  | solve | apply _root_.initial_dual_point_mem_effective_domain_minimization_view <;> assumption
  | solve | symm; apply _root_.initial_dual_point_mem_effective_domain_minimization_view <;> assumption

#print axioms recovered_12
alias «initial_dual_point_mem_effective_domain_minimization_view» := recovered_12

private lemma recovered_13
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hu : u ∈ prox[f] x) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memProx_implies_effectiveDomain_and_innerSupport")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memProx_implies_effectiveDomain_and_innerSupport") (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (u := u) (hu := hu)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memProx_implies_effectiveDomain_and_innerSupport") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memProx_implies_effectiveDomain_and_innerSupport") <;> assumption

#print axioms recovered_13
alias «memProx_implies_effectiveDomain_and_innerSupport» := recovered_13

private lemma recovered_14
    (g : E → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g)
    (c : PosReal) {x u : E}
    (hu : u ∈ prox[((c : EReal) • g)] x) :
    u ∈ effective_domain g ∧
      ∀ y ∈ effective_domain g,
        ((inner ℝ ((1 / c : ℝ) • (x - u)) (y - u) : ℝ) : EReal) ≤ g y - g u := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memScaledProx_implies_effectiveDomain_and_innerSupport")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memScaledProx_implies_effectiveDomain_and_innerSupport") (g := g) (hg_proper := hg_proper) (hg_convex := hg_convex) (c := c) (x := x) (u := u) (hu := hu)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memScaledProx_implies_effectiveDomain_and_innerSupport") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.DualBlockMinimizationView.0.memScaledProx_implies_effectiveDomain_and_innerSupport") <;> assumption

#print axioms recovered_14
alias «memScaledProx_implies_effectiveDomain_and_innerSupport» := recovered_14

lemma recovered_15
    [FiniteDimensional ℝ E]
    (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {xTilde : E} {v yNext : Fin p → E} {i : Fin p}
    (hv : v ∈ finite_domain (q(f, g)))
    (hyNext : yNext ∈ dual_block_proximal_gradient_primal_y_step g σ xTilde v i) :
    yNext ∈ finite_domain (q(f, g)) := by
  first
  | exact _root_.dual_block_primal_y_step_mem_finite_domain
  | exact _root_.dual_block_primal_y_step_mem_finite_domain (σ := σ) (f := f) (g := g) (h_problem := h_problem) (xTilde := xTilde) (v := v) (yNext := yNext) (i := i) (hv := hv) (hyNext := hyNext)
  | solve | apply _root_.dual_block_primal_y_step_mem_finite_domain <;> assumption
  | solve | symm; apply _root_.dual_block_primal_y_step_mem_finite_domain <;> assumption

#print axioms recovered_15
alias «dual_block_primal_y_step_mem_finite_domain» := recovered_15
end


end


end Recovery_F_c3e0f84c010390eaa35c603f
