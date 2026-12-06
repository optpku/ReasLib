/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic

public section

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace KernelMoment

/- vogel | Chap07.Prop_7_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Prop_7_19.KernelMoment
The Chapter 7 kernel moment integrand is `u ↦ u^s / (1 + u^p)^j`.
-/
#check (_root_.KernelMoment.integrand : ℝ → ℕ → ℝ → ℝ → ℝ)

#check (_root_.KernelMoment.integrand_def :
  ∀ (p : ℝ) (j : ℕ) (s u : ℝ),
    integrand p j s u = u ^ s / (1 + u ^ p) ^ j)

/- The finite positive-step quadrature sum `S_{p,j}^s(n,h)` from Proposition 7.19.
The Lean definition takes any real step `h`. -/
#check (_root_.KernelMoment.quadratureSum : ℝ → ℕ → ℝ → ℕ → ℝ → ℝ)

#check (_root_.KernelMoment.quadratureSum_def :
  ∀ (p : ℝ) (j : ℕ) (s : ℝ) (n : ℕ) (h : ℝ),
    quadratureSum p j s n h =
      h * Finset.sum (Finset.Icc 1 n) (fun k ↦ integrand p j s ((k : ℝ) * h)))

/- The infinite-step series `S_{p,j}^s(∞,h)` used in the proof of Proposition 7.19.
The Lean definition uses the totalized sum for any real step `h`. -/
#check (_root_.KernelMoment.quadratureSeries : ℝ → ℕ → ℝ → ℝ → ℝ)

#check (_root_.KernelMoment.quadratureSeries_def :
  ∀ (p : ℝ) (j : ℕ) (s h : ℝ),
    quadratureSeries p j s h =
      tsum (fun k : ℕ ↦ h * integrand p j s (((k + 1 : ℕ) : ℝ) * h)))

/- The improper kernel moment integral `I_{p,j}^s = ∫_0^∞ u^s / (1 + u^p)^j du`,
formalized by the totalized Bochner integral. -/
#check (_root_.KernelMoment.integral : ℝ → ℕ → ℝ → ℝ)

#check (_root_.KernelMoment.integral_def :
  ∀ (p : ℝ) (j : ℕ) (s : ℝ),
    integral p j s =
      MeasureTheory.integral (Measure.restrict volume (Set.Ioi (0 : ℝ)))
        (fun u ↦ integrand p j s u))

namespace Notation

/-- Scoped notation for the Chapter 7 quadrature sum `S_{p,j}^s(n,h)`. -/
scoped notation "S_{" p "," j "}^{" s "}(" n "," h ")" => quadratureSum p j s n h

/-- Scoped notation for the Chapter 7 infinite quadrature series `S_{p,j}^s(∞,h)`. -/
scoped notation "S_{" p "," j "}^{" s "}(∞," h ")" => quadratureSeries p j s h

/-- Scoped notation for the Chapter 7 kernel moment integral `I_{p,j}^s`. -/
scoped notation "I_{" p "," j "}^{" s "}" => integral p j s

end Notation

end KernelMoment
