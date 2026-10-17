import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_593ea6e03f7dd269cefd96b4



-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Proposition 5.2 is `source-facing`: the mathematical object is the affine functional
`x ↦ b x + c`. The `core/canonical` owners already live upstream as Chapter 5's
`is_l_smooth_on` and mathlib's calculus API for continuous linear maps, so the derivative field is
derived directly from `ContinuousLinearMap.fderiv` and `fderiv_add_const` rather than through any
local wrapper. -/

-- Proof sketch: the Fréchet derivative of `x ↦ b x + c` is the constant map `fun _ ↦ b`, so the
-- derivative field is `0`-Lipschitz on `Set.univ`; differentiability at every point follows from
-- the standard derivative formula for continuous linear maps and addition of a constant.
/-  Proposition 5.2: every affine functional `x ↦ b x + c` on a real normed space is globally
`0`-smooth. -/

theorem recovered_0 (b : E →L[ℝ] ℝ) (c : ℝ) :
    is_l_smooth_on (fun x ↦ b x + c) Set.univ 0 := by
  first
  | exact _root_.is_l_smooth_affine_functional
  | exact _root_.is_l_smooth_affine_functional (b := b) (c := c)
  | solve | apply _root_.is_l_smooth_affine_functional <;> assumption

#print axioms recovered_0
end


end


end Recovery_F_593ea6e03f7dd269cefd96b4
