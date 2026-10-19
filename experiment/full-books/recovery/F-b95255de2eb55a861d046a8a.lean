import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b95255de2eb55a861d046a8a

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name











                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                         
                                                                          
                                                                               
                                                                                            
                                                                                              
                                                                                                 
                                                                                              
recall IsProperExtendedRealFunction
recall is_convex_function
recall biconjugate_function

                                                                                              
                                 

private lemma recovered_0
    (L : StrongDual ℝ (E × ℝ)) (z : E) (s : ℝ) :
    L (z, s) =
      ((L.comp (ContinuousLinearMap.inl ℝ E ℝ) : StrongDual ℝ E) : Module.Dual ℝ E) z +
        L (0, 1) * s := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.prodSeparator_apply_eq_dual_add_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.prodSeparator_apply_eq_dual_add_smul") (L := L) (z := z) (s := s)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.prodSeparator_apply_eq_dual_add_smul") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f) (y : Module.Dual ℝ E) :
    conjugate_function f y ≠ ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_neBot_of_proper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_neBot_of_proper") (f := f) (hproper := hproper) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_neBot_of_proper") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    conjugate_function f g ≤ (g x : EReal) - f x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_le_pairingSub_of_memSubdifferential")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_le_pairingSub_of_memSubdifferential") (f := f) (hproper := hproper) (x := x) (g := g) (hg := hg)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_le_pairingSub_of_memSubdifferential") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    g ∈ effective_domain (conjugate_function f) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.mem_effectiveDomain_conjugateFunction_of_memSubdifferential")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.mem_effectiveDomain_conjugateFunction_of_memSubdifferential") (f := f) (hproper := hproper) (x := x) (g := g) (hg := hg)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.mem_effectiveDomain_conjugateFunction_of_memSubdifferential") <;> assumption

#print axioms recovered_3
section

variable [FiniteDimensional ℝ E]

                                                                                                
          

private lemma recovered_4
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f) (hconvex : is_convex_function f) :
    ∃ y : Module.Dual ℝ E, y ∈ effective_domain (conjugate_function f) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.exists_dual_mem_effectiveDomain_conjugate_of_proper_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.exists_dual_mem_effectiveDomain_conjugate_of_proper_convex") (f := f) (hproper := hproper) (hconvex := hconvex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.exists_dual_mem_effectiveDomain_conjugate_of_proper_convex") <;> assumption

#print axioms recovered_4
end

                                                                                               
                                                             

private lemma recovered_5
    (f : E → EReal) (y : Module.Dual ℝ E) {K : ℝ}
    (hK : ∀ z ∈ effective_domain f, (y z : EReal) - f z ≤ (K : EReal)) :
    conjugate_function f y ≤ (K : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_le_of_integrand_le_on_effectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_le_of_integrand_le_on_effectiveDomain") (f := f) (y := y) (K := K) (hK := hK)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.conjugateFunction_le_of_integrand_le_on_effectiveDomain") <;> assumption

#print axioms recovered_5

private lemma recovered_6
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {x : E} {t K : ℝ} {y : Module.Dual ℝ E}
    (hconj_le : conjugate_function f y ≤ (K : EReal))
    (hstrict : t + K < y x) :
    (t : EReal) < biconjugate_function f x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.ereal_lt_biconjugate_of_dualWitness")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.ereal_lt_biconjugate_of_dualWitness") (f := f) (hproper := hproper) (x := x) (t := t) (K := K) (y := y) (hconj_le := hconj_le) (hstrict := hstrict)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.ereal_lt_biconjugate_of_dualWitness") <;> assumption

#print axioms recovered_6

private lemma recovered_7
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    {a yHat : Module.Dual ℝ E} {x : E} {u t : ℝ}
    (ha : ∀ z ∈ effective_domain f, a z < u) (hax : u < a x)
    (hyHat_eff : yHat ∈ effective_domain (conjugate_function f)) :
    ∃ y : Module.Dual ℝ E, ∃ K : ℝ,
      conjugate_function f y ≤ (K : EReal) ∧ t + K < y x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.exists_dualWitness_of_horizontalSeparator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.exists_dualWitness_of_horizontalSeparator") (f := f) (hproper := hproper) (a := a) (yHat := yHat) (x := x) (u := u) (t := t) (ha := ha) (hax := hax) (hyHat_eff := hyHat_eff)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.exists_dualWitness_of_horizontalSeparator") <;> assumption

#print axioms recovered_7
section

variable [FiniteDimensional ℝ E]

                                                                                     
                              

private lemma recovered_8
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f) (hconvex : is_convex_function f)
    {x : E} {t : ℝ} (ht : (t : EReal) < f x) :
    (t : EReal) < biconjugate_function f x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.ereal_lt_biconjugate_of_lt_value")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.ereal_lt_biconjugate_of_lt_value") (f := f) (hproper := hproper) (hclosed := hclosed) (hconvex := hconvex) (x := x) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2.0.ereal_lt_biconjugate_of_lt_value") <;> assumption

#print axioms recovered_8

theorem recovered_9
    (f : E → EReal) (hproper : IsProperExtendedRealFunction f)
    (hclosed : LowerSemicontinuous f) (hconvex : is_convex_function f) :
    biconjugate_function f = f := by
  first
  | exact _root_.biconjugate_function_eq_self_of_proper_closed_convex
  | exact _root_.biconjugate_function_eq_self_of_proper_closed_convex (f := f) (hproper := hproper) (hclosed := hclosed) (hconvex := hconvex)
  | solve | apply _root_.biconjugate_function_eq_self_of_proper_closed_convex <;> assumption

#print axioms recovered_9
end

end



end Recovery_F_b95255de2eb55a861d046a8a
