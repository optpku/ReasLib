/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import ReasLib.Analysis.Convex.Subgradient

/-!
# Continuity of algebraic supporting functionals

If a real-valued function on a normed space is continuous at a base point,
every algebraic linear functional that gives a global affine support there
is continuous. Evaluating the supporting inequality at displacements in
both directions bounds the functional between two quantities tending to
zero.
-/

@[expose] public section

section

open scoped Topology

/- An algebraic support of a real-valued function continuous at the base point is continuous. -/
theorem LinearMap.continuous_of_support_at_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (p : Module.Dual ℝ E) (hc : ContinuousAt f x)
    (hp : ∀ y, f x + p (y-x) ≤ f y) : Continuous p := by
  apply continuous_of_tendsto_nhds_zero p
  have htplus : Filter.Tendsto (fun z:E => x+z) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const.add continuous_id).tendsto (0:E) :
      Filter.Tendsto (fun z:E => x+z) (𝓝 0) (𝓝 (x+0)))
  have htminus : Filter.Tendsto (fun z:E => x-z) (𝓝 0) (𝓝 x) := by
    simpa using! ((continuous_const.sub continuous_id).tendsto (0:E) :
      Filter.Tendsto (fun z:E => x-z) (𝓝 0) (𝓝 (x-0)))
  have hplus : Filter.Tendsto (fun z => f (x+z)-f x) (𝓝 (0:E)) (𝓝 0) := by
    have h := (hc.tendsto.comp htplus).sub_const (f x)
    simpa only [add_zero,sub_self] using! h
  have hminus : Filter.Tendsto (fun z => f x-f (x-z)) (𝓝 (0:E)) (𝓝 0) := by
    have h := Filter.Tendsto.const_sub (f x)
      (hc.tendsto.comp htminus)
    simpa only [sub_zero,sub_self] using! h
  apply hminus.squeeze hplus
  · intro z
    have h := hp (x-z)
    have he : x-z-x = -z := by abel
    rw [he,map_neg] at h
    linarith
  · intro z
    have h := hp (x+z)
    rw [add_sub_cancel_left] at h
    linarith
