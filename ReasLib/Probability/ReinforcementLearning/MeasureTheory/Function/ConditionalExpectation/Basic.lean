/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Algebra.Monoid

import ReasLib.Probability.ReinforcementLearning.Defs
import ReasLib.Probability.ReinforcementLearning.MeasureTheory.Function.L1Space.Integrable

/-!
# Conditional expectation for stochastic processes

This file gives a coordinatewise criterion for pulling a real Euclidean vector out of
the conditional expectation of an inner product.
-/

open Filter
open scoped RealInnerProductSpace

namespace MeasureTheory

/-- Conditional expectation onto a sub-σ-algebra with σ-finite trimmed measure commutes
almost everywhere with taking the real Euclidean inner product against a vector whose
coordinates are almost everywhere strongly measurable with respect to that sub-σ-algebra,
provided the second vector and each coordinatewise product are integrable. -/
theorem condExp_inner
  {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {d : ℕ}
  {f g : Ω → EuclideanSpace ℝ (Fin d)}
  (hm : m ≤ m₀)
  [SigmaFinite (μ.trim hm)]
  (hgInt : Integrable g μ)
  (hfgInt : ∀ i, Integrable ((fun ω ↦ f ω i) * fun ω ↦ g ω i) μ)
  (hf : ∀ i, AEStronglyMeasurable[m] (fun ω ↦ f ω i) μ) :
  μ[fun ω => ⟪f ω, g ω⟫ | m] =ᵐ[μ] fun ω => ⟪f ω, μ[g|m] ω⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hgiInt : ∀ i, Integrable (fun ω => g ω i) μ := by
      intro i
      exact ContinuousLinearMap.integrable_comp
        (𝕜 := ℝ) (EuclideanSpace.proj i) hgInt
    have : (fun ω => ∑ i, g ω i * f ω i)
      = ∑ i, (fun ω => f ω i) * (fun ω => g ω i) := by
        ext ω
        simp [Finset.sum_apply, mul_comm]
    rw [this]
    apply EventuallyEq.trans
    apply condExp_finsetSum
    intro i hi
    exact hfgInt i
    apply EventuallyEq.trans
    apply _root_.eventuallyEq_sum
    intro i hi
    apply EventuallyEq.trans
    apply condExp_mul_of_aestronglyMeasurable_left
    exact hf i
    exact hfgInt i
    exact hgiInt i
    have := (ContinuousLinearMap.comp_condExp_comm (m := m) hgInt (EuclideanSpace.proj i)).symm
    apply Eventually.mono this
    intro ω hω
    simp
    case g => exact fun i ω => f ω i * μ[g|m] ω i
    simp
    apply Or.inl
    refine Eq.trans ?_ (Eq.trans hω ?_)
    apply congrFun
    apply congrArg
    ext ω
    simp
    simp
    apply Eventually.of_forall
    intro ω
    simp
    apply Finset.sum_congr rfl
    intro i hi
    simp [mul_comm]


end MeasureTheory
