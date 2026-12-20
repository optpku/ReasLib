/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Guangxuan Pan, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Pointwise limits of convex functions

A pointwise limit along a nontrivial filter of real-valued convex functions
on a common convex set is convex on that set. The proof passes the convexity
inequality to the limit at two points and their convex combination.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 10.
-/

public section

open Filter

namespace ConvexOn

/-- If convex functions converge pointwise on a convex set, the pointwise limit is convex. -/
theorem of_pointwise_tendsto {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    {l : Filter ι} [l.NeBot]
    {C : Set E} (hCconv : Convex ℝ C)
    {f : ι → E → Real} {g : E → Real}
    (hg : ∀ x ∈ C, Filter.Tendsto (fun i => f i x) l (nhds (g x)))
    (hfconv : ∀ i, ConvexOn ℝ C (f i)) : ConvexOn ℝ C g := by
  refine ⟨hCconv, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : a • x + b • y ∈ C := hCconv hx hy ha hb hab
  have htL :
      Filter.Tendsto (fun i => f i (a • x + b • y)) l
        (nhds (g (a • x + b • y))) :=
    hg _ hxy
  have htx : Filter.Tendsto (fun i => f i x) l (nhds (g x)) := hg x hx
  have hty : Filter.Tendsto (fun i => f i y) l (nhds (g y)) := hg y hy
  have htR :
      Filter.Tendsto (fun i => a * f i x + b * f i y) l (nhds (a * g x + b * g y)) := by
    have h1 : Filter.Tendsto (fun i => a * f i x) l (nhds (a * g x)) :=
      tendsto_const_nhds.mul htx
    have h2 : Filter.Tendsto (fun i => b * f i y) l (nhds (b * g y)) :=
      tendsto_const_nhds.mul hty
    simpa [mul_add] using h1.add h2
  have hEv :
      (∀ᶠ i in l, f i (a • x + b • y) ≤ a * f i x + b * f i y) := by
    exact Filter.Eventually.of_forall fun i => by
      simpa [smul_eq_mul] using (hfconv i).2 hx hy ha hb hab
  have hle :
      g (a • x + b • y) ≤ a * g x + b * g y :=
    tendsto_le_of_eventuallyLE htL htR hEv
  simpa [smul_eq_mul] using hle

end ConvexOn
