/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Taylor.Formula
public import ReasLib.Analysis.Calculus.FDeriv.Second
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Second-order Taylor expansion

The gradient and Hessian give the second-order Taylor formula under explicit Fréchet
derivative hypotheses. Local `C²` regularity supplies both hypotheses.
-/

open Asymptotics
open scoped Topology

universe u

/- vogel | Chap02.Theorem_2_42 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Theorem_2_42.Taylor

For a real-valued function on a real Hilbert space, Fréchet differentiability near `f`
and Fréchet differentiability of the derivative map at `f` give a second-order Taylor
expansion in terms of the gradient and Hessian. One remainder is little-o of the squared
increment norm at zero and gives the equality for every increment.
-/
#check (_root_.secondOrderTaylorFormulaAt :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : H → ℝ) (f : H)
    (hJ₁ : ∀ᶠ y in 𝓝 f, HasFDerivAt J (fderiv ℝ J y) y)
    (hJ₂ : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) f) f),
    ∃ r : H → ℝ,
      r =o[𝓝 (0 : H)] (fun h ↦ ‖h‖ ^ 2) ∧
      ∀ h : H,
        J (f + h) = J f + inner ℝ (gradient J f) h +
          (1 / 2 : ℝ) * inner ℝ (hessian J f h) h + r h)

/- A `C²` hypothesis at `f` supplies both Fréchet derivative conditions on a real
inner product space without requiring completeness. -/
#check (_root_.hasSecondDerivativeData_of_contDiffAt :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : H → ℝ) (f : H) (hJ : ContDiffAt ℝ 2 J f),
    (∀ᶠ y in 𝓝 f, HasFDerivAt J (fderiv ℝ J y) y) ∧
      HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) f) f)
