import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_58
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d87f0f0a3dcbf7c7f73aa304





-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u v

noncomputable section

section

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/-  Helper for Theorem 6.58: if `f` attains `⊥`, then every Moreau envelope value of `f` is
already `⊥`. -/

lemma recovered_0
    {F : Type*} [NormedAddCommGroup F] {f : F → EReal}
    (hbot : ∃ u, f u = ⊥) (μ : PosReal) (x : F) :
    M[μ, f] x = ⊥ := by
  first
  | exact _root_.moreau_envelope_eq_bot_of_exists_eq_bot
  | exact _root_.moreau_envelope_eq_bot_of_exists_eq_bot (F := F) (f := f) (hbot := hbot) (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_eq_bot_of_exists_eq_bot <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : ∀ i, E i → EReal) (μ : PosReal) (x u : PiLp (2 : ENNReal) E) :
    PiLp.separableSum f u + ((((1 / (2 * μ) : ℝ) * ‖x - u‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      ∑ i, (f i (u i) + ((((1 / (2 * μ) : ℝ) * ‖x i - u i‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
  first
  | exact _root_.separable_moreau_objective_eq_sum_coordinate_objectives
  | exact _root_.separable_moreau_objective_eq_sum_coordinate_objectives (f := f) (μ := μ) (x := x) (u := u)
  | solve | apply _root_.separable_moreau_objective_eq_sum_coordinate_objectives <;> assumption

#print axioms recovered_1

lemma recovered_2
    {α β : Type*} (g : α → EReal) (h : β → EReal)
    (hg_ne_bot : ∀ a, g a ≠ ⊥)
    (hg_dom : ∃ a, g a < ⊤) (hh_dom : ∃ b, h b < ⊤) :
    (⨅ p : α × β, g p.1 + h p.2) = (⨅ a, g a) + ⨅ b, h b := by
  first
  | exact _root_.iInf_prod_add_eq_add_iInf_of_ne_bot_of_lt_top_witness
  | exact _root_.iInf_prod_add_eq_add_iInf_of_ne_bot_of_lt_top_witness (α := α) (β := β) (g := g) (h := h) (hg_ne_bot := hg_ne_bot) (hg_dom := hg_dom) (hh_dom := hh_dom)
  | solve | apply _root_.iInf_prod_add_eq_add_iInf_of_ne_bot_of_lt_top_witness <;> assumption

#print axioms recovered_2

lemma recovered_3 :
    ∀ {n : ℕ} {A : Fin n → Type*} (G : ∀ i, A i → EReal),
      (∀ i a, G i a ≠ ⊥) →
      (∀ i, ∃ a, G i a < ⊤) →
      (⨅ u : (i : Fin n) → A i, ∑ i, G i (u i)) = ∑ i, ⨅ a, G i a
  := by
  first
  | exact _root_.iInf_sum_fin_eq_sum_iInf_of_ne_bot_of_lt_top_witness
  | solve | apply _root_.iInf_sum_fin_eq_sum_iInf_of_ne_bot_of_lt_top_witness <;> assumption

#print axioms recovered_3

lemma recovered_4
    {κ : Type*} [Fintype κ] {A : κ → Type*} (G : ∀ i, A i → EReal)
    (hG_ne_bot : ∀ i a, G i a ≠ ⊥) (hG_dom : ∀ i, ∃ a, G i a < ⊤) :
    (⨅ u : (i : κ) → A i, ∑ i, G i (u i)) = ∑ i, ⨅ a, G i a := by
  first
  | exact _root_.iInf_sum_pi_eq_sum_iInf_of_ne_bot_of_lt_top_witness
  | exact _root_.iInf_sum_pi_eq_sum_iInf_of_ne_bot_of_lt_top_witness (κ := κ) (A := A) (G := G) (hG_ne_bot := hG_ne_bot) (hG_dom := hG_dom)
  | solve | apply _root_.iInf_sum_pi_eq_sum_iInf_of_ne_bot_of_lt_top_witness <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : ∀ i, E i → EReal) (hdom : ∀ i, (effective_domain (f i)).Nonempty)
    (μ : PosReal) (x : PiLp (2 : ENNReal) E) :
    M[μ, PiLp.separableSum f] x = ∑ i, M[μ, f i] (x i) := by
  first
  | exact _root_.moreau_envelope_separableSum_eq_sum
  | exact _root_.moreau_envelope_separableSum_eq_sum (f := f) (hdom := hdom) (μ := μ) (x := x)
  | solve | apply _root_.moreau_envelope_separableSum_eq_sum <;> assumption

#print axioms recovered_5
end


end


end Recovery_F_d87f0f0a3dcbf7c7f73aa304
