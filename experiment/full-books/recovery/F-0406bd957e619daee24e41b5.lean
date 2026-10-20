import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_8
import ReasLib.Analysis.Calculus.DirectionalDerivative
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.FiniteDomain
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0406bd957e619daee24e41b5






                                                                               

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (f : E → EReal) (x : E)

                                                                                              
                                                                          
                                                               
                                                                                      
                                                                                        
                                                                                          
                                                                                                  
                                                                                                 
                                                                                               
        
recall directional_derivative
recall has_directional_derivative_at
recall IsProperExtendedRealFunction
recall is_convex_function
recall is_convex_function_iff_segment_ineq
recall finite_domain

                                                                                               
                      

theorem recovered_0
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    ∀ y : E, f y ≠ ⊥ := by
  first
  | exact _root_.valueNeBotOfMemInteriorFiniteDomain
  | exact _root_.valueNeBotOfMemInteriorFiniteDomain (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.valueNeBotOfMemInteriorFiniteDomain <;> assumption
  | solve | symm; apply _root_.valueNeBotOfMemInteriorFiniteDomain <;> assumption

#print axioms recovered_0

theorem recovered_1
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain
  | exact _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain <;> assumption
  | solve | symm; apply _root_.properExtendedRealFunctionOfConvexInteriorFiniteDomain <;> assumption

#print axioms recovered_1

lemma recovered_2
    (hx : x ∈ interior (finite_domain f)) (d : E) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x + t • d ∈ finite_domain f := by
  first
  | exact _root_.eventuallyMemFiniteDomainAlong
  | exact _root_.eventuallyMemFiniteDomainAlong (hx := hx) (d := d)
  | solve | apply _root_.eventuallyMemFiniteDomainAlong <;> assumption
  | solve | symm; apply _root_.eventuallyMemFiniteDomainAlong <;> assumption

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
  | solve | symm; apply _root_.tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt <;> assumption

#print axioms recovered_3

theorem recovered_4
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    IsProperExtendedRealFunction (directional_derivative f x) := by
  first
  | exact _root_.directionalDerivativeIsProperExtendedRealFunction
  | exact _root_.directionalDerivativeIsProperExtendedRealFunction (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeIsProperExtendedRealFunction <;> assumption
  | solve | symm; apply _root_.directionalDerivativeIsProperExtendedRealFunction <;> assumption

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
  | solve | symm; apply _root_.directionalDerivativeSegmentIneq <;> assumption

#print axioms recovered_5

lemma recovered_6
    (hx : x ∈ interior (finite_domain f)) {d : E} {a ℓ : ℝ}
    (ha : 0 ≤ a) (h : has_directional_derivative_at f x d (ℓ : EReal)) :
    has_directional_derivative_at f x (a • d) ((a * ℓ : ℝ) : EReal) := by
  first
  | exact _root_.hasDirectionalDerivativeAtNonnegSmul
  | exact _root_.hasDirectionalDerivativeAtNonnegSmul (hx := hx) (d := d) (a := a) (ℓ := ℓ) (ha := ha) (h := h)
  | solve | apply _root_.hasDirectionalDerivativeAtNonnegSmul <;> assumption
  | solve | symm; apply _root_.hasDirectionalDerivativeAtNonnegSmul <;> assumption

#print axioms recovered_6

theorem recovered_7
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f)) :
    is_convex_function (directional_derivative f x) := by
  first
  | exact _root_.directional_derivative_is_convex_function
  | exact _root_.directional_derivative_is_convex_function (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directional_derivative_is_convex_function <;> assumption
  | solve | symm; apply _root_.directional_derivative_is_convex_function <;> assumption

#print axioms recovered_7

theorem recovered_8
    (hconvex : is_convex_function f) (hx : x ∈ interior (finite_domain f))
    (a : ℝ) (ha : 0 ≤ a) (d : E) :
    directional_derivative f x (a • d) = (a : EReal) * directional_derivative f x d := by
  first
  | exact _root_.directional_derivative_nonneg_smul
  | exact _root_.directional_derivative_nonneg_smul (hconvex := hconvex) (hx := hx) (a := a) (ha := ha) (d := d)
  | solve | apply _root_.directional_derivative_nonneg_smul <;> assumption
  | solve | symm; apply _root_.directional_derivative_nonneg_smul <;> assumption

#print axioms recovered_8
end



end Recovery_F_0406bd957e619daee24e41b5
