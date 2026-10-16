import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4857b8006bdfbb175e74a1a0

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Chapter 2 already provides the source-facing helper `effective_domain` recording the finite-
valued domain of an extended-real-valued function, while mathlib's `StrongConvexOn` supplies the
canonical owner abstraction for the real-valued bridge. -/

/-  Source-side predicate for Definition 5.16: an extended-real-valued function is `σ`-strongly
convex if it never takes
the value `-∞` and satisfies the quadratic Jensen inequality on its effective domain for every
weight `t ∈ [0, 1]`; this segment inequality forces the effective domain to be convex. -/

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-  Helper for Definition 5.16: on the effective domain, the weighted extended-real value is the
coercion of the corresponding weighted real combination of `toReal` values. -/

private theorem recovered_1
    {f : E → EReal} {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (h_ne_bot : ∀ z, f z ≠ ⊥) {t : ℝ} :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.weightedValue_eq_coe_toRealCombo")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.weightedValue_eq_coe_toRealCombo") (f := f) (x := x) (y := y) (hx := hx) (hy := hy) (h_ne_bot := h_ne_bot) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.weightedValue_eq_coe_toRealCombo") <;> assumption

#print axioms recovered_1
omit [NormedSpace ℝ E] in
/-  Helper for Definition 5.16: the strong-convexity right-hand side in `EReal` is the coercion of
the corresponding real-valued expression on the effective domain. -/

private theorem recovered_2
    {f : E → EReal} {σ : ℝ} {x y : E} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) {t : ℝ} :
    (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) =
      ((t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.strongConvexSegmentRhs_coe")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.strongConvexSegmentRhs_coe") (f := f) (σ := σ) (x := x) (y := y) (h_ne_bot := h_ne_bot) (hx := hx) (hy := hy) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.strongConvexSegmentRhs_coe") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ effective_domain f := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.segment_mem_effectiveDomain_of_isStronglyConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.segment_mem_effectiveDomain_of_isStronglyConvex") (f := f) (σ := σ) (hf := hf) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.segment_mem_effectiveDomain_of_isStronglyConvex") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (f (t • x + (1 - t) • y)).toReal ≤
      t * (f x).toReal + (1 - t) * (f y).toReal -
        ((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.toReal_segmentIneq_of_isStronglyConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.toReal_segmentIneq_of_isStronglyConvex") (f := f) (σ := σ) (hf := hf) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.toReal_segmentIneq_of_isStronglyConvex") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    {f : E → EReal} {σ : ℝ}
    (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hsc : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal))
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≤
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y -
        (((σ / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.segmentIneq_of_strongConvexOn_toReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.segmentIneq_of_strongConvexOn_toReal") (f := f) (σ := σ) (h_ne_bot := h_ne_bot) (hsc := hsc) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16.0.segmentIneq_of_strongConvexOn_toReal") <;> assumption

#print axioms recovered_5

theorem recovered_6
    {f : E → EReal} {σ : ℝ} :
    is_strongly_convex_function f σ ↔
      0 < σ ∧
        (∀ x, f x ≠ ⊥) ∧
        StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.is_strongly_convex_function_iff_strongConvexOn_toReal
  | exact _root_.is_strongly_convex_function_iff_strongConvexOn_toReal (f := f) (σ := σ)
  | solve | apply _root_.is_strongly_convex_function_iff_strongConvexOn_toReal <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.strongConvexOn_toReal_of_is_strongly_convex_function
  | exact _root_.strongConvexOn_toReal_of_is_strongly_convex_function (f := f) (σ := σ) (hf := hf)
  | solve | apply _root_.strongConvexOn_toReal_of_is_strongly_convex_function <;> assumption

#print axioms recovered_7

theorem is_strongly_convex_function.recovered_8
    {f : E → EReal} {σ : ℝ} (hf : is_strongly_convex_function f σ) :
    Convex ℝ (effective_domain f) := by
  first
  | exact _root_.is_strongly_convex_function.convex_effective_domain
  | exact _root_.is_strongly_convex_function.convex_effective_domain (f := f) (σ := σ) (hf := hf)
  | solve | apply _root_.is_strongly_convex_function.convex_effective_domain <;> assumption

#print axioms is_strongly_convex_function.recovered_8
end



end Recovery_F_4857b8006bdfbb175e74a1a0
