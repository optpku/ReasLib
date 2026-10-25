import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_6_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import ReasLib.Analysis.Convex.NegativeSqrt
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ff89299cf2294acbefacd86e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name






                                                                               

section

                                                                                              
                                                                                             
                                                                                      
                                                                                                
                          

                                                                                            
             

noncomputable def recovered_0 : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤

                                                                                   

example : @recovered_0 = (by first | exact @_root_.negative_sqrt_extension | (apply _root_.negative_sqrt_extension <;> assumption) | (intros; apply _root_.negative_sqrt_extension <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev negative_sqrt_extension : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤

                                                                                   

@[simp] theorem recovered_1 (x : ℝ) :
    negative_sqrt_extension x = if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.negative_sqrt_extension_apply
  | exact _root_.negative_sqrt_extension_apply (x := x)
  | solve | apply _root_.negative_sqrt_extension_apply <;> assumption
  | solve | symm; apply _root_.negative_sqrt_extension_apply <;> assumption

#print axioms recovered_1
alias «negative_sqrt_extension_apply» := recovered_1

@[simp] theorem recovered_2 {x : ℝ} (hx : 0 ≤ x) :
    negative_sqrt_extension x = ((-Real.sqrt x : ℝ) : EReal) := by
  first
  | exact _root_.negative_sqrt_extension_of_nonneg
  | exact _root_.negative_sqrt_extension_of_nonneg (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_extension_of_nonneg <;> assumption
  | solve | symm; apply _root_.negative_sqrt_extension_of_nonneg <;> assumption

#print axioms recovered_2
alias «negative_sqrt_extension_of_nonneg» := recovered_2

@[simp] theorem recovered_3 {x : ℝ} (hx : x < 0) :
    negative_sqrt_extension x = ⊤ := by
  first
  | exact _root_.negative_sqrt_extension_of_neg
  | exact _root_.negative_sqrt_extension_of_neg (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_extension_of_neg <;> assumption
  | solve | symm; apply _root_.negative_sqrt_extension_of_neg <;> assumption

#print axioms recovered_3
alias «negative_sqrt_extension_of_neg» := recovered_3

theorem recovered_4 :
    effective_domain negative_sqrt_extension = Set.Ici (0 : ℝ) := by
  first
  | exact _root_.negative_sqrt_extension_effective_domain_eq
  | solve | apply _root_.negative_sqrt_extension_effective_domain_eq <;> assumption
  | solve | symm; apply _root_.negative_sqrt_extension_effective_domain_eq <;> assumption

#print axioms recovered_4
alias «negative_sqrt_extension_effective_domain_eq» := recovered_4

@[simp] theorem recovered_5 (x : ℝ) :
    x ∈ effective_domain negative_sqrt_extension ↔ 0 ≤ x := by
  first
  | exact _root_.mem_effective_domain_negative_sqrt_extension
  | exact _root_.mem_effective_domain_negative_sqrt_extension (x := x)
  | solve | apply _root_.mem_effective_domain_negative_sqrt_extension <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_negative_sqrt_extension <;> assumption

#print axioms recovered_5
alias «mem_effective_domain_negative_sqrt_extension» := recovered_5

lemma recovered_6 :
    ∀ x ∈ effective_domain negative_sqrt_extension, negative_sqrt_extension x ≠ ⊥ := by
  first
  | exact _root_.negativeSqrtExtension_neBotOnEffectiveDomain
  | solve | apply _root_.negativeSqrtExtension_neBotOnEffectiveDomain <;> assumption
  | solve | symm; apply _root_.negativeSqrtExtension_neBotOnEffectiveDomain <;> assumption

#print axioms recovered_6
alias «negativeSqrtExtension_neBotOnEffectiveDomain» := recovered_6

lemma recovered_7 :
    Set.EqOn (fun x ↦ (negative_sqrt_extension x).toReal) (fun x ↦ -Real.sqrt x)
      (Set.Ici (0 : ℝ)) := by
  first
  | exact _root_.negativeSqrtExtension_toReal_eqOnIci
  | solve | apply _root_.negativeSqrtExtension_toReal_eqOnIci <;> assumption
  | solve | symm; apply _root_.negativeSqrtExtension_toReal_eqOnIci <;> assumption

#print axioms recovered_7
alias «negativeSqrtExtension_toReal_eqOnIci» := recovered_7

lemma recovered_8 (g : Module.Dual ℝ ℝ) (y : ℝ) :
    g y = y * g 1 := by
                                                                    
  calc
    g y = g (y • (1 : ℝ)) := by simp
    _ = y • g 1 := by rw [map_smul]
    _ = y * g 1 := by simp [smul_eq_mul]
#print axioms recovered_8
alias «realDual_apply_eq_mul_applyOne» := recovered_8

lemma recovered_9 {m : ℝ} (hm : m < 0) :
    -Real.sqrt (1 / (4 * m ^ 2)) < m * (1 / (4 * m ^ 2)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.NegativeSqrt.0.negativeSqrtSmallWitness_ltLinearSlope")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.NegativeSqrt.0.negativeSqrtSmallWitness_ltLinearSlope") (m := m) (hm := hm)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.NegativeSqrt.0.negativeSqrtSmallWitness_ltLinearSlope") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.NegativeSqrt.0.negativeSqrtSmallWitness_ltLinearSlope") <;> assumption

#print axioms recovered_9
alias «negativeSqrtSmallWitness_ltLinearSlope» := recovered_9

theorem recovered_10 :
    is_convex_function negative_sqrt_extension := by
  first
  | exact _root_.negative_sqrt_extension_is_convex_function
  | solve | apply _root_.negative_sqrt_extension_is_convex_function <;> assumption
  | solve | symm; apply _root_.negative_sqrt_extension_is_convex_function <;> assumption

#print axioms recovered_10
alias «negative_sqrt_extension_is_convex_function» := recovered_10

theorem recovered_11 :
    ∂ negative_sqrt_extension(0) = ∅ := by
  first
  | exact _root_.negative_sqrt_extension_subdifferential_zero
  | solve | apply _root_.negative_sqrt_extension_subdifferential_zero <;> assumption
  | solve | symm; apply _root_.negative_sqrt_extension_subdifferential_zero <;> assumption

#print axioms recovered_11
alias «negative_sqrt_extension_subdifferential_zero» := recovered_11
end



end Recovery_F_ff89299cf2294acbefacd86e
