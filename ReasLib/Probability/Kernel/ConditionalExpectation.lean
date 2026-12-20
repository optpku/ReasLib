/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, LeanRLTheory, Shangtong Zhang

Portions from LeanRLTheory are copyright (c) 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
and are released under the MIT license as described in LICENSES/LeanRLTheory.LICENSE.
-/

module

public import ReasLib.Probability.Kernel.MeasureComp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Conditional expectation under kernel mixtures

A common version of conditional expectation for almost every row of a finite kernel
is also a version under the mixed law.
-/

public section

open ProbabilityTheory
open scoped ProbabilityTheory

namespace MeasureTheory.Measure

/-- If `g` is almost everywhere strongly measurable for the sub-σ-algebra `m` under the
mixed law and represents the conditional expectation of `f` for almost every kernel row,
then it also represents the conditional expectation under the mixed law. -/
theorem condExp_comp_eq_of_condExp_eq
    {α β F : Type*} [MeasurableSpace α] {m m₀ : MeasurableSpace β}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure α} [IsFiniteMeasure μ] {κ : Kernel α β} [IsFiniteKernel κ]
    {f g : β → F} (hm : m ≤ m₀) (hf : Integrable f (κ ∘ₘ μ))
    (hg : Integrable g (κ ∘ₘ μ)) (hgm : AEStronglyMeasurable[m] g (κ ∘ₘ μ))
    (hfg : ∀ᵐ a ∂μ, (κ a)[f | m] =ᵐ[κ a] g) :
    (κ ∘ₘ μ)[f | m] =ᵐ[κ ∘ₘ μ] g := by
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun _ _ _ ↦ hg.integrableOn) (fun s hs _ ↦ ?_) hgm
  have hs₀ : MeasurableSet[m₀] s := hm s hs
  rw [← integral_indicator hs₀, ← integral_indicator hs₀,
    integral_comp (hg.indicator hs₀), integral_comp (hf.indicator hs₀)]
  apply integral_congr_ae
  filter_upwards [hfg, ae_integrable_of_integrable_comp hf] with a ha hfa
  rw [integral_indicator hs₀, integral_indicator hs₀]
  exact (integral_congr_ae (ae_restrict_of_ae ha.symm)).trans (setIntegral_condExp hm hfa hs)

end MeasureTheory.Measure
