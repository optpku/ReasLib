/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import ReasLib.Analysis.InverseProblems.LCurve

/-!
# L-curve coordinates, curvature, and corners

The L-curve has logarithmic residual and solution coordinates
`α ↦ Real.log (R α)` and `α ↦ Real.log (S α)`, obtained by applying
`LCurve.logEnergy` to the residual energy `R` and the solution energy `S`.
Its signed curvature can be written in terms of derivatives of the logarithmic
coordinates or directly in terms of the energies and the derivative of `S`,
as in equation (7.32).
-/

#check (_root_.LCurve.logEnergy : (ℝ → ℝ) → ℝ → ℝ)

#check (_root_.LCurve.logEnergy_apply :
  ∀ (E : ℝ → ℝ) (α : ℝ), _root_.LCurve.logEnergy E α = Real.log (E α))

/- vogel | Chap07.Definition_7_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Definition_7_4.Curve -/
#check (_root_.LCurve.curvatureOfLogs : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ)

#check (_root_.LCurve.curvatureOfLogs_def :
  ∀ (X Y : ℝ → ℝ) (α : ℝ),
    _root_.LCurve.curvatureOfLogs X Y α =
      (iteratedDeriv 2 X α * deriv Y α - deriv X α * iteratedDeriv 2 Y α) /
        Real.rpow (deriv X α ^ 2 + deriv Y α ^ 2) (3 / 2 : ℝ))

#check (_root_.LCurve.curvatureFromEnergies : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ)

#check (_root_.LCurve.curvatureFromEnergies_def :
  ∀ (R S : ℝ → ℝ) (α : ℝ),
    _root_.LCurve.curvatureFromEnergies R S α =
      -(R α * S α * (α * R α + α ^ 2 * S α) + (R α * S α) ^ 2 / deriv S α) /
        Real.rpow (R α ^ 2 + α ^ 2 * S α ^ 2) (3 / 2 : ℝ))

/- The corner criterion compares `κ α` against `κ β` for every positive `β`.
When `α` is itself positive, the criterion says that `κ` attains a maximum at
`α` on the positive domain. -/
#check (_root_.LCurve.IsCornerParameter : (ℝ → ℝ) → ℝ → Prop)

#check (_root_.LCurve.IsCornerParameter_iff :
  ∀ (κ : ℝ → ℝ) (α : ℝ),
    _root_.LCurve.IsCornerParameter κ α ↔ IsMaxOn κ (Set.Ioi (0 : ℝ)) α)
