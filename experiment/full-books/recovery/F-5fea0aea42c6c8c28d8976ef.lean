import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_67
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_3
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_45
import ReasLib.Analysis.Optimization.Moreau
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5fea0aea42c6c8c28d8976ef










                                                                               

noncomputable section

universe u

open InnerProductSpace (toDualMap)
open scoped Pointwise

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                              
                                    

lemma recovered_0
    (f : E → EReal) (μ : PosReal) :
    (fun y : E ↦ (f∗) y / (μ : EReal)) = ((((1 / μ : PosReal) : EReal) • (f∗))) := by
  first
  | exact _root_.conjugate_div_eq_inv_pos_smul
  | exact _root_.conjugate_div_eq_inv_pos_smul (f := f) (μ := μ)
  | solve | apply _root_.conjugate_div_eq_inv_pos_smul <;> assumption
  | solve | symm; apply _root_.conjugate_div_eq_inv_pos_smul <;> assumption

#print axioms recovered_0
alias «conjugate_div_eq_inv_pos_smul» := recovered_0

lemma recovered_1
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) (x u : E) (hprox : prox[((μ : EReal) • f)] x = {u}) :
    prox[((((1 / μ : PosReal) : EReal) • (f∗)))] ((μ : ℝ)⁻¹ • x) =
      {((μ : ℝ)⁻¹ • (x - u))} := by
  first
  | exact _root_.dual_moreau_prox_eq_singleton
  | exact _root_.dual_moreau_prox_eq_singleton (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (μ := μ) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.dual_moreau_prox_eq_singleton <;> assumption
  | solve | symm; apply _root_.dual_moreau_prox_eq_singleton <;> assumption

#print axioms recovered_1
alias «dual_moreau_prox_eq_singleton» := recovered_1

lemma recovered_2
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) (x u : E)
    (hprox : prox[((μ : EReal) • f)] x = {u}) :
    f u + (f∗) ((μ : ℝ)⁻¹ • (x - u)) =
      ((inner ℝ u ((μ : ℝ)⁻¹ • (x - u)) : ℝ) : EReal) := by
  first
  | exact _root_.fenchel_young_eq_of_scaled_prox_singleton
  | exact _root_.fenchel_young_eq_of_scaled_prox_singleton (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (μ := μ) (x := x) (u := u) (hprox := hprox)
  | solve | apply _root_.fenchel_young_eq_of_scaled_prox_singleton <;> assumption
  | solve | symm; apply _root_.fenchel_young_eq_of_scaled_prox_singleton <;> assumption

#print axioms recovered_2
alias «fenchel_young_eq_of_scaled_prox_singleton» := recovered_2

lemma recovered_3
    (μ : PosReal) (x u : E) :
    ((((1 / (2 * ((1 / μ : PosReal) : ℝ)) : ℝ) *
        ‖((μ : ℝ)⁻¹ • x) - ((μ : ℝ)⁻¹ • (x - u) )‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      ((((1 / (2 * (μ : ℝ)) : ℝ) * ‖u‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.dual_quadratic_term_eq_scaled_norm
  | exact _root_.dual_quadratic_term_eq_scaled_norm (μ := μ) (x := x) (u := u)
  | solve | apply _root_.dual_quadratic_term_eq_scaled_norm <;> assumption
  | solve | symm; apply _root_.dual_quadratic_term_eq_scaled_norm <;> assumption

#print axioms recovered_3
alias «dual_quadratic_term_eq_scaled_norm» := recovered_3

theorem recovered_4
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (μ : PosReal) (x : E) :
    M[μ, f] x + M[1 / μ, f∗] ((μ : ℝ)⁻¹ • x) = ω(μ) x := by
  first
  | exact _root_.moreau_envelope_decomposition
  | exact _root_.moreau_envelope_decomposition (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_decomposition <;> assumption
  | solve | symm; apply _root_.moreau_envelope_decomposition <;> assumption

#print axioms recovered_4
alias «moreau_envelope_decomposition» := recovered_4
end


end


end Recovery_F_5fea0aea42c6c8c28d8976ef
