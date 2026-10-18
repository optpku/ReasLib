import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6eb326a7b45768282a329868

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                                
                                                                                              
                                                                                               
                                                                                       
                                                                                             
                                                                                              
                

recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall subdifferential
recall mem_subdifferential
recall subdifferential_nonempty_at_relativeInterior_point
recall intrinsicInterior
recall translatedEffectiveDomainZero_mem_interior
recall fenchel_split_lagrangian
recall fenchel_split_lagrangian_apply
recall fenchel_dual_objective
recall fenchel_dual_objective_eq_sInf_split_lagrangian
recall fenchel_dual_problem_value
recall fenchel_dual_problem_value_eq_sSup

                                                           
                                                                          

private noncomputable def recovered_0
    (f g : E → EReal) : E → EReal :=
  fun d ↦ sInf (Set.range fun u : E ↦ f u + g (u + d))

                                                                                                  
                               

example : @recovered_0 = @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue") := rfl
#print axioms recovered_0
noncomputable abbrev zeroCaseValue := @recovered_0

private theorem recovered_1
    (f g : E → EReal)
    {u d : E} (hu₁ : u ∈ effective_domain f) (hu₂ : u + d ∈ effective_domain g) :
    d ∈ effective_domain (zeroCaseValue f g) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains") (f := f) (g := g) (u := u) (d := d) (hu₁ := hu₁) (hu₂ := hu₂)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    (f g : E → EReal) (hf_ne_bot : ∀ x : E, f x ≠ ⊥) (hg_ne_bot : ∀ x : E, g x ≠ ⊥)
    {d : E} :
    d ∈ effective_domain (zeroCaseValue f g) ↔
      ∃ u : E, u ∈ effective_domain f ∧ u + d ∈ effective_domain g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.mem_effectiveDomain_zeroCaseValue_iff_exists")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.mem_effectiveDomain_zeroCaseValue_iff_exists") (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (d := d)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.mem_effectiveDomain_zeroCaseValue_iff_exists") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (f g : E → EReal) (hf_ne_bot : ∀ x : E, f x ≠ ⊥) (hg_ne_bot : ∀ x : E, g x ≠ ⊥)
    (hf_convex : is_convex_function f) (hg_convex : is_convex_function g) :
    is_convex_function (zeroCaseValue f g) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_isConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_isConvex") (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (hf_convex := hf_convex) (hg_convex := hg_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_isConvex") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (f g : E → EReal) :
    zeroCaseValue f g (0 : E) = sInf (Set.range fun x : E ↦ f x + g x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_zero_eq_primalValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_zero_eq_primalValue") (f := f) (g := g)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_zero_eq_primalValue") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (f g : E → EReal)
    (hf_ne_bot : ∀ x : E, f x ≠ ⊥) (hg_ne_bot : ∀ x : E, g x ≠ ⊥)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f) ∩
        intrinsicInterior ℝ (effective_domain g)).Nonempty) :
    (0 : E) ∈ intrinsicInterior ℝ (effective_domain (zeroCaseValue f g)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue") (f := f) (g := g) (hf_ne_bot := hf_ne_bot) (hg_ne_bot := hg_ne_bot) (hqual := hqual)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (f g : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g) :
    fenchel_dual_problem_value f g ≤ zeroCaseValue f g (0 : E) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.fenchelDualProblemValue_le_zeroCaseValue_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.fenchelDualProblemValue_le_zeroCaseValue_zero") (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.fenchelDualProblemValue_le_zeroCaseValue_zero") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    (f g : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g)
    {η : Module.Dual ℝ E}
    (hη : η ∈ subdifferential (zeroCaseValue f g) (0 : E)) :
    zeroCaseValue f g (0 : E) ≤ fenchel_dual_objective f g (-η) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero") (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (η := η) (hη := hη)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6.0.zeroCaseValue_le_fenchelDualObjective_of_mem_subdifferential_zero") <;> assumption

#print axioms recovered_7

theorem recovered_8 (f g : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g)
    (hf_convex : is_convex_function f)
    (hg_convex : is_convex_function g)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f) ∩
        intrinsicInterior ℝ (effective_domain g)).Nonempty) :
    sInf (Set.range fun x : E ↦ f x + g x) = fenchel_dual_problem_value f g := by
  first
  | exact _root_.fenchel_duality_value_eq
  | exact _root_.fenchel_duality_value_eq (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (hf_convex := hf_convex) (hg_convex := hg_convex) (hqual := hqual)
  | solve | apply _root_.fenchel_duality_value_eq <;> assumption

#print axioms recovered_8

theorem recovered_9 (f g : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : IsProperExtendedRealFunction g)
    (hf_convex : is_convex_function f)
    (hg_convex : is_convex_function g)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f) ∩
        intrinsicInterior ℝ (effective_domain g)).Nonempty)
    (hfinite : ∃ r : ℝ, fenchel_dual_problem_value f g = (r : EReal)) :
    ∃ y : Module.Dual ℝ E,
      IsGreatest (Set.range (fenchel_dual_objective f g)) (fenchel_dual_objective f g y) := by
  first
  | exact _root_.exists_isGreatest_fenchel_dual_objective_of_finite_value
  | exact _root_.exists_isGreatest_fenchel_dual_objective_of_finite_value (f := f) (g := g) (hf_proper := hf_proper) (hg_proper := hg_proper) (hf_convex := hf_convex) (hg_convex := hg_convex) (hqual := hqual) (hfinite := hfinite)
  | solve | apply _root_.exists_isGreatest_fenchel_dual_objective_of_finite_value <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_6eb326a7b45768282a329868
