/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import ReasLib.Analysis.InnerProductSpace.MonotoneOperator

/-!
# Lifting monotone operators to Bochner L²

The lift of a set-valued operator sends an input function to the square-integrable
functions that belong to its pointwise image almost everywhere. Correspondingly,
graph membership is almost-everywhere pointwise graph membership. Monotonicity
passes to the lift by integrating the pointwise inner-product inequality.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

@[expose] public section

open MeasureTheory
open scoped MeasureTheory InnerProductSpace

universe u v

namespace SetValuedOperator

variable {Ω : Type u} [MeasurableSpace Ω]
variable {H : Type v} [NormedAddCommGroup H]

/-- The almost-everywhere pointwise lift of a set-valued operator to the Bochner `L²` space. -/
def aeL2Lift (𝒜 : SetValuedOperator H H) (μ : Measure Ω) :
    SetValuedOperator (Ω →₂[μ] H) (Ω →₂[μ] H) :=
  fun x ↦ {u | ∀ᵐ ω ∂μ, u ω ∈ 𝒜 (x ω)}

/-- Evaluating `aeL2Lift 𝒜` at `x` gives the set of `L²` functions whose pointwise values lie in
`𝒜 (x ω)` almost everywhere. -/
@[simp] theorem aeL2Lift_apply (𝒜 : SetValuedOperator H H) (μ : Measure Ω) (x : Ω →₂[μ] H) :
    𝒜.aeL2Lift μ x = {u | ∀ᵐ ω ∂μ, u ω ∈ 𝒜 (x ω)} :=
  rfl

/-- Membership in `aeL2Lift 𝒜 x` is exactly the almost-everywhere pointwise membership condition
in `𝒜`. -/
@[simp] theorem mem_aeL2Lift_iff (𝒜 : SetValuedOperator H H)
    (μ : Measure Ω) (x u : Ω →₂[μ] H) :
    u ∈ 𝒜.aeL2Lift μ x ↔ ∀ᵐ ω ∂μ, u ω ∈ 𝒜 (x ω) :=
  Iff.rfl

-- Proof sketch: graph membership in `aeL2Lift 𝒜` is exactly membership in `𝒜` almost everywhere,
-- rewritten through the canonical owner `SetValuedOperator.graph`.
/-- A pair `(x, u)` lies in the graph of `aeL2Lift 𝒜` exactly when its pointwise values lie in
`gra 𝒜` almost everywhere. -/
@[simp] theorem mem_graph_aeL2Lift_iff (𝒜 : SetValuedOperator H H) (μ : Measure Ω)
    (x u : Ω →₂[μ] H) :
    (x, u) ∈ (𝒜.aeL2Lift μ).graph ↔ ∀ᵐ ω ∂μ, (x ω, u ω) ∈ 𝒜.graph := by
  simp only [SetValuedOperator.mem_graph, mem_aeL2Lift_iff]

variable [InnerProductSpace ℝ H]

-- Integrate the pointwise monotonicity inequality using the formula for the L² inner product.
/-- If a set-valued operator on a real inner product space is monotone, then its
almost-everywhere pointwise lift to Bochner L² is monotone. -/
theorem IsMonotone.aeL2Lift {𝒜 : SetValuedOperator H H} (h𝒜 : 𝒜.IsMonotone)
    (μ : Measure Ω) :
    (𝒜.aeL2Lift μ).IsMonotone := by
  rw [SetValuedOperator.isMonotone_iff]
  intro x u y v hu hv
  have hmono := (SetValuedOperator.isMonotone_iff 𝒜).1 h𝒜
  have hu' := (mem_aeL2Lift_iff 𝒜 μ x u).1 hu
  have hv' := (mem_aeL2Lift_iff 𝒜 μ y v).1 hv
  rw [MeasureTheory.L2.inner_def (𝕜 := ℝ)]
  exact integral_nonneg_of_ae <| by
    filter_upwards [hu', hv', Lp.coeFn_sub x y, Lp.coeFn_sub u v] with ω huω hvω hxyω huvω
    rw [hxyω, huvω]
    exact hmono huω hvω

end SetValuedOperator
