import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_03a82de44ce01b165c0fb7a9

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








                                                                               

universe u

open InnerProductSpace (toDualMap)

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

recall effective_domain
recall strongDualSubdifferential
recall subdifferential
recall isMinOn_univ_iff_zero_mem_subdifferential
recall is_subgradient_at_iff_forall_mem_effective_domain
recall convexOn_toReal_of_is_convex_function
recall combo_mem_effective_domain_of_is_convex_function

                                                                                                 
                                                                    

private lemma recovered_0 {a : EReal} (ha_top : a ≠ ⊤) (ha_bot : a ≠ ⊥) (α : ℝ) :
    a - α = (((a.toReal - α : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39.0.ereal_sub_real_eq_coe_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39.0.ereal_sub_real_eq_coe_sub") (a := a) (ha_top := ha_top) (ha_bot := ha_bot) (α := α)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39.0.ereal_sub_real_eq_coe_sub") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39.0.ereal_sub_real_eq_coe_sub") <;> assumption

#print axioms recovered_0

lemma recovered_1 (x u y : E) :
    (1 / 2 : ℝ) * ‖y - x‖ ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) + inner ℝ (u - x) (y - u) +
        (1 / 2 : ℝ) * ‖y - u‖ ^ (2 : ℕ) := by
  first
  | exact _root_.quadratic_translate_identity
  | exact _root_.quadratic_translate_identity (x := x) (u := u) (y := y)
  | solve | apply _root_.quadratic_translate_identity <;> assumption
  | solve | symm; apply _root_.quadratic_translate_identity <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x : E) {u : E}
    (hu : u ∈ prox[f] x) :
    u ∈ effective_domain f := by
  first
  | exact _root_.mem_effective_domain_of_mem_prox
  | exact _root_.mem_effective_domain_of_mem_prox (f := f) (hf_proper := hf_proper) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.mem_effective_domain_of_mem_prox <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_of_mem_prox <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) (hprox : prox[f] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  first
  | exact _root_.prox_singleton_implies_effective_domain_and_inner_support
  | exact _root_.prox_singleton_implies_effective_domain_and_inner_support (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.prox_singleton_implies_effective_domain_and_inner_support <;> assumption
  | solve | symm; apply _root_.prox_singleton_implies_effective_domain_and_inner_support <;> assumption

#print axioms recovered_3

lemma recovered_4
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x u : E)
    (hu : u ∈ effective_domain f)
    (hineq : ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u) :
    prox[f] x = {u} := by
  first
  | exact _root_.prox_eq_singleton_of_effective_domain_and_inner_support
  | exact _root_.prox_eq_singleton_of_effective_domain_and_inner_support (f := f) (hf_proper := hf_proper) (x := x) (u := u) (hu := hu) (hineq := hineq)
  | solve | apply _root_.prox_eq_singleton_of_effective_domain_and_inner_support <;> assumption
  | solve | symm; apply _root_.prox_eq_singleton_of_effective_domain_and_inner_support <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f) (x u : E) :
    toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u ↔
      u ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  first
  | exact _root_.toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le
  | exact _root_.toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le (f := f) (hf_proper := hf_proper) (x := x) (u := u)
  | solve | apply _root_.toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le <;> assumption
  | solve | symm; apply _root_.toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) :
    prox[f] x = {u} ↔
      toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u := by
  first
  | exact _root_.prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
  | exact _root_.prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (u := u)
  | solve | apply _root_.prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential <;> assumption
  | solve | symm; apply _root_.prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential <;> assumption

#print axioms recovered_6

theorem recovered_7
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) (x u : E) :
    List.TFAE
      [prox[f] x = {u},
        toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u,
        ∀ y, ((inner ℝ (x - u) (y - u) : ℝ) : EReal) ≤ f y - f u] := by
  first
  | exact _root_.prox_eq_singleton_tfae_strongDualSubdifferential_inner_le
  | exact _root_.prox_eq_singleton_tfae_strongDualSubdifferential_inner_le (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (u := u)
  | solve | apply _root_.prox_eq_singleton_tfae_strongDualSubdifferential_inner_le <;> assumption
  | solve | symm; apply _root_.prox_eq_singleton_tfae_strongDualSubdifferential_inner_le <;> assumption

#print axioms recovered_7
end



end Recovery_F_03a82de44ce01b165c0fb7a9
