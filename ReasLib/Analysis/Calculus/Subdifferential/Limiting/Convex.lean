/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Convex
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Within.Real

/-!
# Strong limiting subgradients of convex functions

For a real-valued convex function on the whole normed space, the strong
limiting subdifferential equals the convex subdifferential. Fréchet
subgradients along the approximating sequence give global supporting
inequalities. These inequalities pass to the limit using convergence of
the base points, function values, and dual functionals. The reverse
inclusion uses the equality of the convex and Fréchet subdifferentials
and the constant sequence.
-/

@[expose] public section

section

open Set Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {x : E}


theorem ConvexOn.strongLimitingSubdifferentialAt_eq_subdifferentialAt (hf : ConvexOn ℝ univ f) :
    strongLimitingSubdifferentialAt f x = subdifferentialAt f x := by
  apply Subset.antisymm
  · rintro p ⟨u,hu,hfu,q,hq,hm⟩
    rw [← subdifferentialWithinAt_univ]
    intro y hy
    have hc : Continuous (fun a : E × StrongDual ℝ E => a.2 (y-a.1)) :=
      continuous_snd.clm_apply (continuous_const.sub continuous_fst)
    have ht : Tendsto (fun n => f (u n)+q n (y-u n)) atTop
        (𝓝 (f x+p (y-x))) := hfu.add
      (hc.continuousAt.tendsto.comp (hu.prodMk_nhds hq))
    apply le_of_tendsto ht
    filter_upwards [] with n
    have h : q n ∈ subdifferentialAt f (u n) := by
      rw [← hf.frechetSubdifferentialAt_eq_subdifferentialAt]; exact hm n
    rw [← subdifferentialWithinAt_univ] at h
    exact h y hy
  · intro p hp
    apply frechetSubdifferentialAt_subset_strongLimitingSubdifferentialAt f x
    rwa [hf.frechetSubdifferentialAt_eq_subdifferentialAt]
