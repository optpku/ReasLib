import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import ReasLib.Analysis.Convex.PartialInfimum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_eec314c92851d941705a6e87



                                                                               

universe u v

section

variable {E : Type u} {V : Type v}
variable [AddCommMonoid E] [Module ℝ E]
variable [AddCommMonoid V] [Module ℝ V]

                                                                                               
              

lemma recovered_0 [Nonempty V]
    {f : E × V → EReal} {x : E} {a : EReal}
    (h : sInf (Set.range (fun y : V ↦ f (x, y))) < a) :
    ∃ y : V, f (x, y) < a := by
  first
  | exact _root_.exists_fiber_lt_of_sInf_range_lt
  | exact _root_.exists_fiber_lt_of_sInf_range_lt (f := f) (x := x) (a := a) (h := h)
  | solve | apply _root_.exists_fiber_lt_of_sInf_range_lt <;> assumption
  | solve | symm; apply _root_.exists_fiber_lt_of_sInf_range_lt <;> assumption

#print axioms recovered_0

lemma recovered_1 {z : EReal} {r : ℝ}
    (h : ∀ ε > 0, z ≤ ((r + ε : ℝ) : EReal)) : z ≤ (r : EReal) := by
  first
  | exact _root_.ereal_le_coe_of_forall_pos_add
  | exact _root_.ereal_le_coe_of_forall_pos_add (z := z) (r := r) (h := h)
  | solve | apply _root_.ereal_le_coe_of_forall_pos_add <;> assumption
  | solve | symm; apply _root_.ereal_le_coe_of_forall_pos_add <;> assumption

#print axioms recovered_1

lemma recovered_2 [Nonempty V]
    {f : E × V → EReal} (hf : is_convex_function f)
    {x₁ x₂ : E} {r₁ r₂ a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hε : 0 < ε)
    (hx₁ : sInf (Set.range (fun y : V ↦ f (x₁, y))) ≤ (r₁ : EReal))
    (hx₂ : sInf (Set.range (fun y : V ↦ f (x₂, y))) ≤ (r₂ : EReal)) :
    sInf (Set.range (fun y : V ↦ f (a • x₁ + b • x₂, y)))
      ≤ ((a * r₁ + b * r₂ + ε : ℝ) : EReal) := by
  first
  | exact _root_.partialInf_combo_le_addEps_of_epigraph
  | exact _root_.partialInf_combo_le_addEps_of_epigraph (f := f) (hf := hf) (x₁ := x₁) (x₂ := x₂) (r₁ := r₁) (r₂ := r₂) (a := a) (b := b) (ε := ε) (ha := ha) (hb := hb) (hab := hab) (hε := hε) (hx₁ := hx₁) (hx₂ := hx₂)
  | solve | apply _root_.partialInf_combo_le_addEps_of_epigraph <;> assumption
  | solve | symm; apply _root_.partialInf_combo_le_addEps_of_epigraph <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f : E × V → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ sInf (Set.range (fun y : V ↦ f (x, y)))) := by
  first
  | exact _root_.partial_infimum_is_convex_function
  | exact _root_.partial_infimum_is_convex_function (f := f) (hf := hf)
  | solve | apply _root_.partial_infimum_is_convex_function <;> assumption
  | solve | symm; apply _root_.partial_infimum_is_convex_function <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f : E × V → EReal} (hf : is_convex_function f) :
    is_convex_function (fun x ↦ ⨅ y : V, f (x, y)) := by
  first
  | exact _root_.partial_iInf_is_convex_function
  | exact _root_.partial_iInf_is_convex_function (f := f) (hf := hf)
  | solve | apply _root_.partial_iInf_is_convex_function <;> assumption
  | solve | symm; apply _root_.partial_iInf_is_convex_function <;> assumption

#print axioms recovered_4
end



end Recovery_F_eec314c92851d941705a6e87
