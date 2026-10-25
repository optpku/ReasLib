import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ff17fb0a63b7ae3642a4bab2








                                                                               

open InnerProductSpace (toDualMap)
open scoped Gradient

universe u

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (f : E → EReal) (μ : PosReal)

recall effective_domain
recall is_convex_function
recall subdifferential
recall strongDualSubdifferential
recall prox_singleton_implies_effective_domain_and_inner_support
recall prox_eq_singleton_iff_toDualMap_sub_mem_strongDualSubdifferential
recall toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le

                                    

                                                                                              
         

                                                                           
                                                                                              
                                                                             
                                                                                             
                                 
                                                                                              
          

                                                                                               
                                                                                              
                                                          

                                                                                                
            

lemma recovered_0
    (hf_proper : IsProperExtendedRealFunction f) :
    IsProperExtendedRealFunction (((μ : EReal) • f)) := by
  first
  | exact _root_.scaled_function_proper_of_pos
  | exact _root_.scaled_function_proper_of_pos (hf_proper := hf_proper)
  | solve | apply _root_.scaled_function_proper_of_pos <;> assumption
  | solve | symm; apply _root_.scaled_function_proper_of_pos <;> assumption

#print axioms recovered_0

lemma recovered_1
    (hf_proper : IsProperExtendedRealFunction f) (x : E) :
    x ∈ effective_domain (((μ : EReal) • f)) ↔ x ∈ effective_domain f := by
  first
  | exact _root_.mem_effective_domain_scaled_function_iff
  | exact _root_.mem_effective_domain_scaled_function_iff (hf_proper := hf_proper) (x := x)
  | solve | apply _root_.mem_effective_domain_scaled_function_iff <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_scaled_function_iff <;> assumption

#print axioms recovered_1

lemma recovered_2
    (y : E) (hy : y ∈ effective_domain f) :
    ((((μ : EReal) • f) y).toReal) = (μ : ℝ) * (f y).toReal := by
  first
  | exact _root_.scaled_function_value_toReal_eq_mul
  | exact _root_.scaled_function_value_toReal_eq_mul (y := y) (hy := hy)
  | solve | apply _root_.scaled_function_value_toReal_eq_mul <;> assumption
  | solve | symm; apply _root_.scaled_function_value_toReal_eq_mul <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) :
    is_convex_function (((μ : EReal) • f)) := by
  first
  | exact _root_.scaled_function_convex_of_pos
  | exact _root_.scaled_function_convex_of_pos (hf_proper := hf_proper) (hf_convex := hf_convex)
  | solve | apply _root_.scaled_function_convex_of_pos <;> assumption
  | solve | symm; apply _root_.scaled_function_convex_of_pos <;> assumption

#print axioms recovered_3

lemma recovered_4
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    u ∈ effective_domain f ∧
      ∀ y ∈ effective_domain f,
        ((inner ℝ ((1 / μ : ℝ) • (x - u)) (y - u) : ℝ) : EReal) ≤ f y - f u := by
  first
  | exact _root_.scaled_prox_singleton_support_of_proper_convex
  | exact _root_.scaled_prox_singleton_support_of_proper_convex (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.scaled_prox_singleton_support_of_proper_convex <;> assumption
  | solve | symm; apply _root_.scaled_prox_singleton_support_of_proper_convex <;> assumption

#print axioms recovered_4

lemma recovered_5 (x y u : E) :
    (1 / (2 * μ : ℝ)) * ‖y - u‖ ^ (2 : ℕ) =
      (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
        inner ℝ ((1 / μ : ℝ) • (x - u)) (y - x) +
        (1 / (2 * μ : ℝ)) * ‖y - x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.quadratic_penalty_expand_at_fixed_point
  | exact _root_.quadratic_penalty_expand_at_fixed_point (x := x) (y := y) (u := u)
  | solve | apply _root_.quadratic_penalty_expand_at_fixed_point <;> assumption
  | solve | symm; apply _root_.quadratic_penalty_expand_at_fixed_point <;> assumption

#print axioms recovered_5

lemma recovered_6 (x y u v : E) :
    inner ℝ ((1 / μ : ℝ) • (x - u)) (v - u) +
        (1 / (2 * μ : ℝ)) * ‖y - v‖ ^ (2 : ℕ) =
      (1 / (2 * μ : ℝ)) * ‖x - u‖ ^ (2 : ℕ) +
        inner ℝ ((1 / μ : ℝ) • (x - u)) (y - x) +
        (1 / (2 * μ : ℝ)) * ‖v - (u + (y - x))‖ ^ (2 : ℕ) := by
  first
  | exact _root_.quadratic_completion_lower_bound
  | exact _root_.quadratic_completion_lower_bound (x := x) (y := y) (u := u) (v := v)
  | solve | apply _root_.quadratic_completion_lower_bound <;> assumption
  | solve | symm; apply _root_.quadratic_completion_lower_bound <;> assumption

#print axioms recovered_6

lemma recovered_7 {z : EReal} {a b : ℝ}
    (ha : ((a : ℝ) : EReal) ≤ z) (hb : z ≤ ((b : ℝ) : EReal)) :
    z ≠ ⊥ ∧ z ≠ ⊤ ∧ a ≤ z.toReal ∧ z.toReal ≤ b := by
  first
  | exact _root_.finite_ereal_sandwich_toReal_bounds
  | exact _root_.finite_ereal_sandwich_toReal_bounds (z := z) (a := a) (b := b) (ha := ha) (hb := hb)
  | solve | apply _root_.finite_ereal_sandwich_toReal_bounds <;> assumption
  | solve | symm; apply _root_.finite_ereal_sandwich_toReal_bounds <;> assumption

#print axioms recovered_7

lemma recovered_8
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    let F : E → ℝ := fun y ↦ (M[μ, f] y).toReal
    let g : E := (1 / μ : ℝ) • (x - u)
    ∀ h : E,
      0 ≤ F (x + h) - F x - inner ℝ g h ∧
        F (x + h) - F x - inner ℝ g h ≤ (1 / (2 * μ : ℝ)) * ‖h‖ ^ (2 : ℕ) := by
  first
  | exact _root_.moreau_envelope_toReal_remainder_bounds_of_scaled_prox_eq_singleton
  | exact _root_.moreau_envelope_toReal_remainder_bounds_of_scaled_prox_eq_singleton (hf_proper := hf_proper) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.moreau_envelope_toReal_remainder_bounds_of_scaled_prox_eq_singleton <;> assumption
  | solve | symm; apply _root_.moreau_envelope_toReal_remainder_bounds_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_8

lemma recovered_9 {R : E → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hR : ∀ h, 0 ≤ R h ∧ R h ≤ c * ‖h‖ ^ (2 : ℕ)) :
    R =o[nhds 0] fun h : E => h := by
  first
  | exact _root_.quad_remainder_isLittleO_of_two_sided_bound
  | exact _root_.quad_remainder_isLittleO_of_two_sided_bound (R := R) (c := c) (hc := hc) (hR := hR)
  | solve | apply _root_.quad_remainder_isLittleO_of_two_sided_bound <;> assumption
  | solve | symm; apply _root_.quad_remainder_isLittleO_of_two_sided_bound <;> assumption

#print axioms recovered_9

theorem recovered_10
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    HasGradientAt (fun y ↦ (M[μ, f] y).toReal) ((1 / μ : ℝ) • (x - u)) x := by
  first
  | exact _root_.hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton
  | exact _root_.hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton <;> assumption
  | solve | symm; apply _root_.hasGradientAt_moreau_envelope_toReal_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_10

theorem recovered_11
    (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    ∇ (fun y ↦ (M[μ, f] y).toReal) x = (1 / μ : ℝ) • (x - u) := by
  first
  | exact _root_.moreau_envelope_gradient_formula_of_scaled_prox_eq_singleton
  | exact _root_.moreau_envelope_gradient_formula_of_scaled_prox_eq_singleton (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.moreau_envelope_gradient_formula_of_scaled_prox_eq_singleton <;> assumption
  | solve | symm; apply _root_.moreau_envelope_gradient_formula_of_scaled_prox_eq_singleton <;> assumption

#print axioms recovered_11
end


end


end Recovery_F_ff17fb0a63b7ae3642a4bab2
