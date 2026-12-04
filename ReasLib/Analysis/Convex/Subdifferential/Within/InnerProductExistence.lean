/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module

public import ReasLib.Analysis.Convex.Subdifferential.Within.Existence
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct

/-!
# Existence of vector subgradients within a set

Riesz representation turns a continuous linear support of a convex function
into a vector subgradient at any interior point where the function is
continuous in a real Hilbert space. In finite dimensions, a real-valued
convex function on the whole space is continuous, so its vector
subdifferential is nonempty everywhere.
-/

@[expose] public section

section

open Set InnerProductSpace
/- Riesz transports an interior continuous-dual support to a vector support. -/
theorem ConvexOn.innerProductSubdifferentialWithinAt_nonempty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {s : Set E} {x : E} (hf : ConvexOn ℝ s f)
    (hc : ContinuousAt f x) (hx : x ∈ interior s) :
    (innerProductSubdifferentialWithinAt f s x).Nonempty := by
  obtain ⟨p,hp⟩ := hf.subdifferentialWithinAt_nonempty hc hx
  refine ⟨(toDual ℝ E).symm p, ?_⟩
  change toDualMap ℝ E ((toDual ℝ E).symm p) ∈ subdifferentialWithinAt f s x
  rw [← toDual_apply_eq_toDualMap_apply, (toDual ℝ E).apply_symm_apply]
  exact hp
