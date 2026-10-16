import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_12
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_81b540c1a4a1e412476f3ea1



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

section

variable {n : ℕ} {p : ENNReal} [Fact (1 ≤ p)]

local notation "E" => WithLp p (Fin n → ℝ)

/-
Theorem 5.12 is a `bridge/view` item. Its owner abstractions are the chapter predicate
`is_l_smooth_on`, specialized to `Set.univ`, and mathlib's Lipschitz/Fréchet-derivative API. The
only primitive mathematical data is the `C²` function `f`; the Hessian bound is the derived
pointwise estimate on
`fderiv ℝ (fderiv ℝ f)`.
-/

-- Proof sketch: for `(ii) → (i)`, integrate the derivative of `fderiv ℝ f` along each line
-- segment and bound the resulting Bochner integral by the uniform operator-norm estimate on the
-- Hessian. For `(i) → (ii)`, evaluate the `L`-Lipschitz estimate for `fderiv ℝ f` on small
-- increments `x + t • d`, divide by `t`, and pass to the limit using the `C²` hypothesis.
/-  Helper for Theorem 5.12: a `C²` function has a globally differentiable derivative field. -/

lemma recovered_0 {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) := by
  first
  | exact _root_.differentiableFderivOfContDiffTwo
  | exact _root_.differentiableFderivOfContDiffTwo (f := f) (hf := hf)
  | solve | apply _root_.differentiableFderivOfContDiffTwo <;> assumption

#print axioms recovered_0

lemma recovered_1 {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 2 f)
    (hH : ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (L : ℝ)) :
    LipschitzOnWith L (fderiv ℝ f) Set.univ := by
  first
  | exact _root_.lipschitzOnWithFderivOfHessianBound
  | exact _root_.lipschitzOnWithFderivOfHessianBound (f := f) (L := L) (hf := hf) (hH := hH)
  | solve | apply _root_.lipschitzOnWithFderivOfHessianBound <;> assumption

#print axioms recovered_1

lemma recovered_2 {f : E → ℝ} {L : NNReal}
    (hs : is_l_smooth_on f Set.univ L) :
    ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (L : ℝ) := by
  first
  | exact _root_.hessianOperatorNormLeOfIsLSmooth
  | exact _root_.hessianOperatorNormLeOfIsLSmooth (f := f) (L := L) (hs := hs)
  | solve | apply _root_.hessianOperatorNormLeOfIsLSmooth <;> assumption

#print axioms recovered_2

theorem recovered_3
    {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 2 f) :
    is_l_smooth_on f Set.univ L ↔
      ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ (L : ℝ) := by
  first
  | exact _root_.is_l_smooth_iff_hessian_operator_norm_le
  | exact _root_.is_l_smooth_iff_hessian_operator_norm_le (f := f) (L := L) (hf := hf)
  | solve | apply _root_.is_l_smooth_iff_hessian_operator_norm_le <;> assumption

#print axioms recovered_3

theorem recovered_4
    {f : E → ℝ} {L : NNReal} (hf : ContDiff ℝ 2 f) :
    is_l_smooth_on f Set.univ L ↔
      ∀ x : E, ‖fderiv ℝ (fderiv ℝ f) x‖₊ ≤ L := by
  first
  | exact _root_.is_l_smooth_iff_hessian_operator_nnnorm_le
  | exact _root_.is_l_smooth_iff_hessian_operator_nnnorm_le (f := f) (L := L) (hf := hf)
  | solve | apply _root_.is_l_smooth_iff_hessian_operator_nnnorm_le <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_81b540c1a4a1e412476f3ea1
