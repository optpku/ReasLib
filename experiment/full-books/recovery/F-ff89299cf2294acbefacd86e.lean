import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_6_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ff89299cf2294acbefacd86e






-- Declarations for this item will be appended below by the statement pipeline.

section

/- Proposition 3.6.1 is `source-facing`: it studies one concrete extended-real-valued example.
The primitive data is just the explicit function that equals `x ↦ -√x` on `[0, ∞)` and `⊤` on
`(-∞, 0)`. The proposition clauses stay at the chapter owners `is_convex_function` and
`subdifferential`, and the only extra API is the minimal pointwise evaluation interface for this
concrete source object. -/

/-  The extended-real function equal to `-√x` on the nonnegative ray and `∞` on the negative
half-line. -/

noncomputable def recovered_0 : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤

/-  Evaluating `negative_sqrt_extension` returns the defining piecewise formula. -/

example : @recovered_0 = @_root_.negative_sqrt_extension := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (x : ℝ) :
    negative_sqrt_extension x = if 0 ≤ x then ((-Real.sqrt x : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.negative_sqrt_extension_apply
  | exact _root_.negative_sqrt_extension_apply (x := x)
  | solve | apply _root_.negative_sqrt_extension_apply <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2 {x : ℝ} (hx : 0 ≤ x) :
    negative_sqrt_extension x = ((-Real.sqrt x : ℝ) : EReal) := by
  first
  | exact _root_.negative_sqrt_extension_of_nonneg
  | exact _root_.negative_sqrt_extension_of_nonneg (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_extension_of_nonneg <;> assumption

#print axioms recovered_2

@[simp] theorem recovered_3 {x : ℝ} (hx : x < 0) :
    negative_sqrt_extension x = ⊤ := by
  first
  | exact _root_.negative_sqrt_extension_of_neg
  | exact _root_.negative_sqrt_extension_of_neg (x := x) (hx := hx)
  | solve | apply _root_.negative_sqrt_extension_of_neg <;> assumption

#print axioms recovered_3

theorem recovered_4 :
    effective_domain negative_sqrt_extension = Set.Ici (0 : ℝ) := by
  first
  | exact _root_.negative_sqrt_extension_effective_domain_eq
  | solve | apply _root_.negative_sqrt_extension_effective_domain_eq <;> assumption

#print axioms recovered_4

@[simp] theorem recovered_5 (x : ℝ) :
    x ∈ effective_domain negative_sqrt_extension ↔ 0 ≤ x := by
  first
  | exact _root_.mem_effective_domain_negative_sqrt_extension
  | exact _root_.mem_effective_domain_negative_sqrt_extension (x := x)
  | solve | apply _root_.mem_effective_domain_negative_sqrt_extension <;> assumption

#print axioms recovered_5

lemma recovered_6 :
    ∀ x ∈ effective_domain negative_sqrt_extension, negative_sqrt_extension x ≠ ⊥ := by
  first
  | exact _root_.negativeSqrtExtension_neBotOnEffectiveDomain
  | solve | apply _root_.negativeSqrtExtension_neBotOnEffectiveDomain <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    Set.EqOn (fun x ↦ (negative_sqrt_extension x).toReal) (fun x ↦ -Real.sqrt x)
      (Set.Ici (0 : ℝ)) := by
  first
  | exact _root_.negativeSqrtExtension_toReal_eqOnIci
  | solve | apply _root_.negativeSqrtExtension_toReal_eqOnIci <;> assumption

#print axioms recovered_7

lemma recovered_8 (g : Module.Dual ℝ ℝ) (y : ℝ) :
    g y = y * g 1 := by
  first
  | exact _root_.realDual_apply_eq_mul_applyOne
  | exact _root_.realDual_apply_eq_mul_applyOne (g := g) (y := y)
  | solve | apply _root_.realDual_apply_eq_mul_applyOne <;> assumption

#print axioms recovered_8

lemma recovered_9 {m : ℝ} (hm : m < 0) :
    -Real.sqrt (1 / (4 * m ^ 2)) < m * (1 / (4 * m ^ 2)) := by
  first
  | exact _root_.negativeSqrtSmallWitness_ltLinearSlope
  | exact _root_.negativeSqrtSmallWitness_ltLinearSlope (m := m) (hm := hm)
  | solve | apply _root_.negativeSqrtSmallWitness_ltLinearSlope <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    is_convex_function negative_sqrt_extension := by
  first
  | exact _root_.negative_sqrt_extension_is_convex_function
  | solve | apply _root_.negative_sqrt_extension_is_convex_function <;> assumption

#print axioms recovered_10

theorem recovered_11 :
    ∂ negative_sqrt_extension(0) = ∅ := by
  first
  | exact _root_.negative_sqrt_extension_subdifferential_zero
  | solve | apply _root_.negative_sqrt_extension_subdifferential_zero <;> assumption

#print axioms recovered_11
end



end Recovery_F_ff89299cf2294acbefacd86e
