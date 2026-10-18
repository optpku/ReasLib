import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7ea13046efc3bd4c2b251cf0






-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

section

open Metric

variable {E : Type u} [SeminormedAddCommGroup E]

-- Proof sketch: unfold `infimal_convolution`, expand `δ_C`, and use
-- `infDist_eq_iInf` to identify the infimum over `C` of the distances `dist x y = ‖x - y‖`
-- with the pointwise infimum over all `y : E` of `δ_C y + ‖x - y‖`.
/-  Helper for Example 2.6: for a nonempty set `C` in a real seminormed
space, the distance to `C` is the
infimal convolution of the extended indicator `δ_C` with the norm function `h₁(z) = ‖z‖`.

The source example applies this identity to convex sets, but convexity is not needed for the
equality itself. -/

theorem recovered_0
    (C : Set E) (hCne : C.Nonempty) (x : E) :
    (δ_ C □ fun z : E ↦ (‖z‖ : EReal)) x =
      (Metric.infDist x C : EReal) := by
  first
  | exact _root_.infimal_convolution_extendedIndicator_norm_eq_infDist
  | exact _root_.infimal_convolution_extendedIndicator_norm_eq_infDist (C := C) (hCne := hCne) (x := x)
  | solve | apply _root_.infimal_convolution_extendedIndicator_norm_eq_infDist <;> assumption

#print axioms recovered_0
end

section

open Metric

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-  Helper for Example 2.6: the extended indicator `δ_ C` of a convex set is convex as an
`EReal`-valued function. -/

lemma recovered_1 (C : Set E) (hC : Convex ℝ C) :
    is_convex_function (δ_ C) := by
  first
  | exact _root_.extendedIndicator_isConvexFunction_of_convex
  | exact _root_.extendedIndicator_isConvexFunction_of_convex (C := C) (hC := hC)
  | solve | apply _root_.extendedIndicator_isConvexFunction_of_convex <;> assumption

#print axioms recovered_1
omit [NormedSpace ℝ E] in
/-  Helper for Example 2.6: when `C` is nonempty, the infimal convolution `δ_ C □ ‖·‖` is finite
everywhere, so its effective domain is all of `Set.univ`. -/

lemma recovered_2
    (C : Set E) (hCne : C.Nonempty) :
    effective_domain (δ_ C □ fun z : E ↦ (‖z‖ : EReal)) = Set.univ := by
  first
  | exact _root_.effectiveDomain_infimalConvolutionExtendedIndicatorNorm_eq_univ
  | exact _root_.effectiveDomain_infimalConvolutionExtendedIndicatorNorm_eq_univ (C := C) (hCne := hCne)
  | solve | apply _root_.effectiveDomain_infimalConvolutionExtendedIndicatorNorm_eq_univ <;> assumption

#print axioms recovered_2

theorem recovered_3 (C : Set E) (hC : Convex ℝ C) :
    ConvexOn ℝ Set.univ (fun x : E ↦ Metric.infDist x C) := by
  first
  | exact _root_.convexOn_infDist
  | exact _root_.convexOn_infDist (C := C) (hC := hC)
  | solve | apply _root_.convexOn_infDist <;> assumption

#print axioms recovered_3
end

end



end Recovery_F_7ea13046efc3bd4c2b251cf0
