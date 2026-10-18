import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3a2161dfb310a2c1b39a94f5

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u

section ToRealJensen

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {f : E → EReal}

/-  Companion bridge for Proposition 2.2: on the effective domain of a proper convex
extended-real-valued function, the textbook simplex Jensen inequality is the standard real-valued
Jensen inequality for `x ↦ (f x).toReal`. -/

theorem recovered_0 {k : ℕ} [IsProperExtendedRealFunction f]
    (hf : is_convex_function f) (x : Fin k → E) (hx : ∀ i, x i ∈ effective_domain f)
    (w : stdSimplex ℝ (Fin k)) :
    (f (∑ i, w i • x i)).toReal ≤ ∑ i, w i * (f (x i)).toReal := by
  first
  | exact _root_.toReal_convex_function_jensen_inequality
  | exact _root_.toReal_convex_function_jensen_inequality (k := k) (hf := hf) (x := x) (hx := hx) (w := w)
  | solve | apply _root_.toReal_convex_function_jensen_inequality <;> assumption

#print axioms recovered_0
end ToRealJensen

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal}

omit [AddCommMonoid E] [Module ℝ E] in
/-  Helper for Proposition 2.2: a positive simplex weight on a point outside `effective_domain f`
forces the corresponding weighted extended-real value to be `⊤`. -/

private theorem recovered_1 {k : ℕ}
    (x : Fin k → E) (w : stdSimplex ℝ (Fin k)) {i : Fin k}
    (hx : x i ∉ effective_domain f) (hwi : 0 < w i) :
    w i * f (x i) = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.weightedValue_eq_top_of_notMemEffectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.weightedValue_eq_top_of_notMemEffectiveDomain") (k := k) (x := x) (w := w) (i := i) (hx := hx) (hwi := hwi)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.weightedValue_eq_top_of_notMemEffectiveDomain") <;> assumption

#print axioms recovered_1
omit [AddCommMonoid E] [Module ℝ E] in
/-  Helper for Proposition 2.2: if some point outside `effective_domain f` receives nonzero
weight, then the weighted extended-real sum is `⊤`. -/

private theorem recovered_2 {k : ℕ}
    (h_ne_bot : ∀ z, f z ≠ ⊥) (x : Fin k → E) (w : stdSimplex ℝ (Fin k))
    (hbad : ∃ i, x i ∉ effective_domain f ∧ w i ≠ 0) :
    ∑ i, w i * f (x i) = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.weightedValueSum_eq_top_of_exists_notMemEffectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.weightedValueSum_eq_top_of_exists_notMemEffectiveDomain") (k := k) (h_ne_bot := h_ne_bot) (x := x) (w := w) (hbad := hbad)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.weightedValueSum_eq_top_of_exists_notMemEffectiveDomain") <;> assumption

#print axioms recovered_2
omit [AddCommMonoid E] [Module ℝ E] in
/-  Helper for Proposition 2.2: if every point outside `effective_domain f` has zero weight, then
the simplex weights on the effective-domain support still sum to `1`. -/

private theorem recovered_3 {k : ℕ}
    (x : Fin k → E) (w : stdSimplex ℝ (Fin k))
    (hzero : ∀ i, ¬ f (x i) < ⊤ → w i = 0) :
    Finset.sum (Finset.univ.filter (fun i ↦ f (x i) < ⊤)) w = 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.sum_weights_filter_effectiveDomain_eq_one")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.sum_weights_filter_effectiveDomain_eq_one") (k := k) (x := x) (w := w) (hzero := hzero)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.sum_weights_filter_effectiveDomain_eq_one") <;> assumption

#print axioms recovered_3
omit [AddCommMonoid E] [Module ℝ E] in
/-  Helper for Proposition 2.2: on `effective_domain f`, a weighted extended-real term is the
coercion of the corresponding weighted real `toReal` value. -/

private theorem recovered_4
    (h_ne_bot : ∀ z, f z ≠ ⊥) {y : E} (hy : y ∈ effective_domain f) {t : ℝ} :
    t * f y = ((t * (f y).toReal : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.erealWeightedTerm_eq_coe_mul_toReal_of_memEffectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.erealWeightedTerm_eq_coe_mul_toReal_of_memEffectiveDomain") (h_ne_bot := h_ne_bot) (y := y) (hy := hy) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.erealWeightedTerm_eq_coe_mul_toReal_of_memEffectiveDomain") <;> assumption

#print axioms recovered_4
omit [AddCommMonoid E] [Module ℝ E] in
/-  Helper for Proposition 2.2: on a finite effective-domain support, the weighted extended-real
sum is the coercion of the corresponding real sum of `toReal` values. -/

private theorem recovered_5 {k : ℕ}
    (s : Finset (Fin k)) (x : Fin k → E) (a : Fin k → ℝ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hs : ∀ i ∈ s, x i ∈ effective_domain f) :
    Finset.sum s (fun i ↦ a i * f (x i)) =
      ((Finset.sum s (fun i ↦ a i * (f (x i)).toReal) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.erealWeightedSum_eq_coe_sum_toReal_of_memEffectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.erealWeightedSum_eq_coe_sum_toReal_of_memEffectiveDomain") (k := k) (s := s) (x := x) (a := a) (h_ne_bot := h_ne_bot) (hs := hs)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_2.0.erealWeightedSum_eq_coe_sum_toReal_of_memEffectiveDomain") <;> assumption

#print axioms recovered_5

theorem recovered_6 {k : ℕ} (hf : is_convex_function f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) (x : Fin k → E) (w : stdSimplex ℝ (Fin k)) :
    f (∑ i, w i • x i) ≤ ∑ i, w i * f (x i) := by
  first
  | exact _root_.convex_function_jensen_inequality
  | exact _root_.convex_function_jensen_inequality (k := k) (hf := hf) (h_ne_bot := h_ne_bot) (x := x) (w := w)
  | solve | apply _root_.convex_function_jensen_inequality <;> assumption

#print axioms recovered_6
end



end Recovery_F_3a2161dfb310a2c1b39a94f5
