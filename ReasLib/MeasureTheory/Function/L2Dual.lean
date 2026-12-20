/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.DoubleDual
public import ReasLib.MeasureTheory.Function.L2
import ReasLib.Analysis.InnerProductSpace.StrongDual
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The continuous dual of real `L²`

The Fréchet–Riesz theorem represents every continuous real-linear functional
on `L²(μ)` by integration against a unique element of `L²(μ)`. Conversely,
integration against any fixed element defines a continuous linear functional.
The pairing is the integral of the pointwise product. For any measure,
the canonical weak-to-weak-star bidual map of real `L²` has closed range.
-/

public section

namespace MeasureTheory.L2

open scoped MeasureTheory InnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- For any measure `μ`, every continuous real-linear functional on `L²(μ)` has a unique
representative `f` in `L²(μ)` such that its value at every `g` is the integral of `f * g`.
This is the real `L²` form of the Fréchet–Riesz representation theorem. -/
theorem existsUnique_integral_representation (F : Lp ℝ 2 μ →L[ℝ] ℝ) :
    ∃! f : Lp ℝ 2 μ, ∀ g : Lp ℝ 2 μ, F g = ∫ x, f x * g x ∂μ := by
  obtain ⟨f, hf, huniq⟩ := ReasLib.Analysis.InnerProductSpace.existsUnique_inner_right_eq F
  refine ⟨f, ?_, ?_⟩
  · intro g
    calc
      F g = inner ℝ g f := hf g
      _ = inner ℝ f g := real_inner_comm _ _
      _ = ∫ x, f x * g x ∂μ := inner_eq_integral_mul f g
  · intro g hg
    apply huniq g
    intro h
    calc
      F h = ∫ x, g x * h x ∂μ := hg h
      _ = inner ℝ g h := (inner_eq_integral_mul g h).symm
      _ = inner ℝ h g := real_inner_comm _ _

/-- A real-valued function on real `L²(μ)` underlies a continuous linear map if and only if it
sends each `g` to the integral of `f * g` for some fixed `f` in `L²(μ)`. -/
theorem exists_continuousLinearMap_iff_exists_integral_representation (F : Lp ℝ 2 μ → ℝ) :
    (∃ L : Lp ℝ 2 μ →L[ℝ] ℝ, F = L) ↔
      ∃ f : Lp ℝ 2 μ, F = fun g ↦ ∫ x, f x * g x ∂μ := by
  constructor
  · rintro ⟨L, rfl⟩
    obtain ⟨f, hf, -⟩ := existsUnique_integral_representation L
    exact ⟨f, funext hf⟩
  · rintro ⟨f, rfl⟩
    refine ⟨InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) f, funext fun g ↦ ?_⟩
    calc
      ∫ x, f x * g x ∂μ = inner ℝ f g := (inner_eq_integral_mul f g).symm
      _ = (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) f) g := by
        rw [InnerProductSpace.toDual_apply_apply]

/-- For every measure `μ`, the canonical map from real `L²(μ)` with its weak topology
into its weak-star bidual has closed range. -/
theorem isClosed_range_inclusionInDoubleDualWeak
    {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (Lp ℝ 2 μ))) :=
  InnerProductSpace.isClosed_range_inclusionInDoubleDualWeak (Lp ℝ 2 μ)

/-- For any measure `μ` and exponent `p` equal to two, the canonical weak-to-weak-star
bidual map on real `Lp ℝ p μ` has closed range. Substitution transports the normed-space
instances used by the weak topology along the exponent equality. -/
theorem isClosed_range_inclusionInDoubleDualWeak_of_eq_two
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p = 2) :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ (Lp ℝ p μ))) := by
  subst p
  exact isClosed_range_inclusionInDoubleDualWeak μ

end MeasureTheory.L2

end
