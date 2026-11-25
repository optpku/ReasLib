module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.Asymptotics.Defs
import ReasLib.Analysis.Calculus.FDeriv.Taylor
import ReasLib.Analysis.Calculus.FDeriv.Second
import Mathlib.Tactic.Ring

open Asymptotics
open scoped Topology

/-- A real-valued function on a real Hilbert space that has a Fréchet derivative near `f`
and whose derivative map is differentiable at `f` admits a second-order Taylor expansion.
The linear and quadratic terms are given by the gradient and Hessian at `f`, and the
remainder is little-o of the squared norm of the increment at zero. -/
public theorem secondOrderTaylorFormulaAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H)
    (hJ₁ : ∀ᶠ y in 𝓝 f, HasFDerivAt J (fderiv ℝ J y) y)
    (hJ₂ : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) f) f) :
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h := by
  let r : H → ℝ := fun h ↦
    J (f + h) - J f - fderiv ℝ J f h - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ J) f h h
  refine ⟨r, hJ₂.second_order_taylor_isLittleO hJ₁, ?_⟩
  intro h
  rw [inner_gradient_left, hessian_inner]
  dsimp [r]
  ring

/-- A real-valued function J that is C² at f admits a second-order Taylor expansion at f
with linear term given by the gradient and quadratic term given by half the Hessian
quadratic form. A single remainder is little-o of the squared increment norm at zero
and gives the expansion at every increment. -/
public theorem secondOrderTaylorFormulaAt_of_contDiffAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H)
    (hJ : ContDiffAt ℝ 2 J f) :
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h := by
  obtain ⟨hJ₁, hJ₂⟩ := hJ.hasSecondFDerivData
  exact secondOrderTaylorFormulaAt J f hJ₁ hJ₂
