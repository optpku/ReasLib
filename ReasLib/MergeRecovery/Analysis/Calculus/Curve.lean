module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Pi
public import ReasLib.Analysis.Calculus.Curve
public import ReasLib.MergeRecovery.PrivateAccess

@[expose] public section

section

open Set Filter Topology
/-- ReasLib/MergeRecovery/Analysis/Calculus/Curve.lean: The velocity of a right-feasible differentiable curve is a positive tangent direction. -/
theorem HasDerivAt.source0_mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Set E} {x v : E} {γ : ℝ → E}
    (hγ : HasDerivAt γ v 0) (h0 : γ 0 = x)
    (hF : ∀ᶠ t : ℝ in 𝓝[>] 0, γ t ∈ F) : v ∈ posTangentConeAt F x := by
  exact hγ.mem_posTangentConeAt h0 hF

