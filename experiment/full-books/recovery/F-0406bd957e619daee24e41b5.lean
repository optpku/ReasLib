import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0406bd957e619daee24e41b5






-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal) (x : E)

/- Lemma 3.2.1 is `source-facing` in the chapter directional-derivative API. The ambient owner
objects already live upstream: `directional_derivative` from Chapter 3 and
`is_convex_function`, together with its canonical source bridge
`is_convex_function_iff_segment_ineq`, from Chapter 2. Under the present `NormedSpace`
hypotheses the project has no stronger owner abstraction bundling convexity and positive
homogeneity of `directional_derivative f x`, so the public API stays with these two atomic
owner-level consequences instead of introducing a parallel wrapper. The primitive local hypothesis
is the chapter owner `x ∈ interior (finite_domain f)`, from which nearby finiteness is derived as
needed; the earlier split `effective_domain`/`≠ ⊥` assumptions are therefore not kept as public
data. -/
recall directional_derivative
recall has_directional_derivative_at
recall IsProperExtendedRealFunction
recall is_convex_function
recall is_convex_function_iff_segment_ineq
recall finite_domain

/-  Helper for Lemma 3.2.1: one interior finite-domain point of a convex function rules out the
value `⊥` globally. -/

theorem recovered_0
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    ∀ y : E, f y ≠ ⊥ := by
  first
  | exact _root_.convexFunctionNeBotOfMemInteriorFiniteDomain
  | exact _root_.convexFunctionNeBotOfMemInteriorFiniteDomain (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.convexFunctionNeBotOfMemInteriorFiniteDomain <;> assumption

#print axioms recovered_0

theorem recovered_1
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain
  | exact _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hx : x ∈ interior (finite_domain f)) (d : E) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain f := by
  first
  | exact _root_.eventuallyMemFiniteDomainAlong
  | exact _root_.eventuallyMemFiniteDomainAlong (hx := hx) (d := d)
  | solve | apply _root_.eventuallyMemFiniteDomainAlong <;> assumption

#print axioms recovered_2

lemma recovered_3
    (hx : x ∈ interior (finite_domain f)) {d : E} {ℓ : ℝ}
    (h : has_directional_derivative_at f x d (ℓ : EReal)) :
    Tendsto (fun α : ℝ ↦ ((f (x + α • d)).toReal - (f x).toReal) / α)
      (𝓝[>] (0 : ℝ)) (𝓝 ℓ) := by
  first
  | exact _root_.tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt
  | exact _root_.tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt (hx := hx) (d := d) (ℓ := ℓ) (h := h)
  | solve | apply _root_.tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt <;> assumption

#print axioms recovered_3

theorem recovered_4
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    IsProperExtendedRealFunction (directional_derivative f x) := by
  first
  | exact _root_.directionalDerivativeIsProperExtendedRealFunction
  | exact _root_.directionalDerivativeIsProperExtendedRealFunction (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeIsProperExtendedRealFunction <;> assumption

#print axioms recovered_4

lemma recovered_5
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    {d₁ d₂ : E} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    directional_derivative f x (t • d₁ + (1 - t) • d₂) ≤
      (t : EReal) * directional_derivative f x d₁ + (1 - t : EReal) * directional_derivative f x d₂ := by
  first
  | exact _root_.directionalDerivativeSegmentIneq
  | exact _root_.directionalDerivativeSegmentIneq (hconvex := hconvex) (hx := hx) (d₁ := d₁) (d₂ := d₂) (t := t) (ht := ht)
  | solve | apply _root_.directionalDerivativeSegmentIneq <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hx : x ∈ interior (finite_domain f)) {d : E} {a ℓ : ℝ}
    (ha : 0 ≤ a) (h : has_directional_derivative_at f x d (ℓ : EReal)) :
    has_directional_derivative_at f x (a • d) ((a * ℓ : ℝ) : EReal) := by
  first
  | exact _root_.hasDirectionalDerivativeAtNonnegSmul
  | exact _root_.hasDirectionalDerivativeAtNonnegSmul (hx := hx) (d := d) (a := a) (ℓ := ℓ) (ha := ha) (h := h)
  | solve | apply _root_.hasDirectionalDerivativeAtNonnegSmul <;> assumption

#print axioms recovered_6

theorem recovered_7
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    is_convex_function (directional_derivative f x) := by
  first
  | exact _root_.directional_derivative_is_convex_function
  | exact _root_.directional_derivative_is_convex_function (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directional_derivative_is_convex_function <;> assumption

#print axioms recovered_7

theorem recovered_8
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    (a : ℝ) (ha : 0 ≤ a) (d : E) :
    directional_derivative f x (a • d) = (a : EReal) * directional_derivative f x d := by
  first
  | exact _root_.directional_derivative_nonneg_smul
  | exact _root_.directional_derivative_nonneg_smul (hconvex := hconvex) (hx := hx) (a := a) (ha := ha) (d := d)
  | solve | apply _root_.directional_derivative_nonneg_smul <;> assumption

#print axioms recovered_8
end



end Recovery_F_0406bd957e619daee24e41b5
