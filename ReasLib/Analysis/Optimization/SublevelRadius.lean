/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReasLib.Analysis.Optimization.CubicObjective
public import ReasLib.Order.Sublevel

/-!
# Radius of an initial sublevel set

`initialSublevelDistanceSet f x₀` collects the distances from `x₀`
attained by points with objective value at most `f x₀`. An attained maximum
bounds every such distance. It also bounds the distances of points whose
cubically regularized objective is at most `f x₀` when the regularization
parameter is nonnegative.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapter 4, Section 4.2.
-/

@[expose] public section

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E]

/-- The set of distances from `x₀` attained on the initial sublevel set `{x | f x ≤ f x₀}`. -/
def initialSublevelDistanceSet (f : E → ℝ) (x0 : E) : Set ℝ :=
  (fun x : E ↦ ‖x - x0‖) '' (f ⁻¹' Set.Iic (f x0))

/-- A radius belongs to the initial sublevel distance set exactly when it is realized by
some point of the initial sublevel set `{x | f x ≤ f x₀}`. -/
@[simp]
theorem mem_initialSublevelDistanceSet_iff
    {f : E → ℝ} {x0 : E} {r : ℝ} :
    r ∈ initialSublevelDistanceSet f x0 ↔
      ∃ x : E, f x ≤ f x0 ∧ ‖x - x0‖ = r := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_levelSet_iff.mp hx, rfl⟩
  · rintro ⟨x, hx, hnorm⟩
    exact ⟨x, mem_levelSet_iff.mpr hx, hnorm⟩

/-- Any point satisfying the initial sublevel inequality contributes its distance from `x₀`
to the initial sublevel distance set. -/
theorem norm_sub_mem_initialSublevelDistanceSet
    {f : E → ℝ} {x0 x : E} (hx : f x ≤ f x0) :
    ‖x - x0‖ ∈ initialSublevelDistanceSet f x0 :=
  Set.mem_image_of_mem _ (mem_levelSet_iff.mpr hx)

/-- If `D` is an attained maximum of the initial-sublevel distance set, then every point of the
initial sublevel set `f ⁻¹' Set.Iic (f x₀)` is at distance at most `D` from `x₀`. -/
theorem norm_sub_le_of_mem_levelSet_of_isGreatest_initialSublevelDistanceSet
    {f : E → ℝ} {x0 x : E} {D : ℝ}
    (hD : IsGreatest (initialSublevelDistanceSet f x0) D)
    (hx : x ∈ f ⁻¹' Set.Iic (f x0)) :
    ‖x - x0‖ ≤ D :=
  hD.2 (Set.mem_image_of_mem _ hx)

/-- If `D` is an attained maximum of the initial-sublevel distance set, then every point satisfying
`f x ≤ f x₀` is at distance at most `D` from `x₀`. -/
theorem norm_sub_le_of_le_of_isGreatest_initialSublevelDistanceSet
    {f : E → ℝ} {x0 x : E} {D : ℝ}
    (hD : IsGreatest (initialSublevelDistanceSet f x0) D)
    (hx : f x ≤ f x0) :
    ‖x - x0‖ ≤ D :=
  norm_sub_le_of_mem_levelSet_of_isGreatest_initialSublevelDistanceSet hD
    (mem_levelSet_iff.mpr hx)

/-- For a nonnegative cubic regularization parameter `δ`, if the cubically regularized
objective at `x` is at most `f x₀`, then `x` belongs to the initial sublevel set
`{y | f y ≤ f x₀}`. If `D` is an attained maximum of the distances from `x₀` on that
sublevel set, then `‖x - x₀‖ ≤ D`. -/
theorem norm_sub_le_of_cubicSublevel
    (f : E → ℝ) (x0 x : E) {δ : ℝ} (hδ : 0 ≤ δ)
    {D : ℝ}
    (hD : IsGreatest (initialSublevelDistanceSet f x0) D)
    (hx : cubicallyRegularizedObjective f δ x0 x ≤ f x0) :
    ‖x - x0‖ ≤ D := by
  exact
    norm_sub_le_of_le_of_isGreatest_initialSublevelDistanceSet hD
      ((le_cubicRegularizedObjective_of_nonneg f x0 x hδ).trans hx)
