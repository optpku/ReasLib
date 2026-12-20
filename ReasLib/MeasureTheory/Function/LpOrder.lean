/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Convex.Basic

/-!
# Order on Lᵖ spaces

Monotonicity of multiplication by nonnegative scalars passes from the
codomain to the almost-everywhere order on `Lp`. In real `L²`, the
classes that are nonnegative almost everywhere form the upper interval
at zero. This identifies the nonnegative cone as a closed, convex set.
-/

public section

namespace MeasureTheory.Lp

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] {p : ENNReal}
variable [NormedRing 𝕜] [Preorder 𝕜] [NormedAddCommGroup E] [PartialOrder E]
variable [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [PosSMulMono 𝕜 E]

/-- If multiplication by nonnegative scalars is monotone on `E`, it is monotone on
`Lp E p μ` with respect to the almost-everywhere order on representatives. -/
instance instPosSMulMono (μ : Measure Ω) : PosSMulMono 𝕜 (Lp E p μ) where
  smul_le_smul_of_nonneg_left a ha f g hfg := by
    rw [← Lp.coeFn_le] at hfg ⊢
    filter_upwards [Lp.coeFn_smul a f, Lp.coeFn_smul a g, hfg] with x hfa hga hfgx
    rw [hfa, hga]
    simpa [Pi.smul_apply] using smul_le_smul_of_nonneg_left hfgx ha

/-- The cone of almost-everywhere nonnegative classes in real `L²(Ω, μ)`
is the upper interval at zero for the almost-everywhere order. -/
theorem setOf_ae_nonneg_eq_Ici_real_two (μ : Measure Ω) :
    {f : Lp ℝ 2 μ | 0 ≤ᵐ[μ] (f : Ω → ℝ)} = Set.Ici (0 : Lp ℝ 2 μ) := by
  ext f
  simpa [Set.mem_Ici] using (Lp.coeFn_nonneg f)

/-- The set of real `L²(Ω, μ)` classes that are nonnegative almost everywhere is closed. -/
theorem isClosed_setOf_ae_nonneg_real_two (μ : Measure Ω) :
    IsClosed {f : Lp ℝ 2 μ | 0 ≤ᵐ[μ] (f : Ω → ℝ)} := by
  rw [setOf_ae_nonneg_eq_Ici_real_two μ]
  exact isClosed_Ici

/-- The set of real `L²(Ω, μ)` classes that are nonnegative almost everywhere is convex. -/
theorem convex_setOf_ae_nonneg_real_two (μ : Measure Ω) :
    Convex ℝ {f : Lp ℝ 2 μ | 0 ≤ᵐ[μ] (f : Ω → ℝ)} := by
  rw [setOf_ae_nonneg_eq_Ici_real_two μ]
  exact convex_Ici (0 : Lp ℝ 2 μ)

end MeasureTheory.Lp
