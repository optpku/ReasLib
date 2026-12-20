/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Uniform
public import ReasLib.Topology.Compactness.Parameter

/-!
# Uniform norm-ball estimates along compact fibers

Product-neighborhood control along a compact fiber gives a common positive norm radius.
In particular, continuity along the fiber gives uniform control of value oscillation.
-/

public section

open Filter
open scoped Topology

universe u v w

namespace IsCompact

/-- Product-neighborhood control over a compact parameter set holds on one
positive norm ball in the increment variable. -/
lemma exists_pos_forall_of_eventually_nhds_zero {X : Type u} {Y : Type v}
    [SeminormedAddCommGroup X] [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {P : X → Y → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : X × Y in 𝓝 (0, y), P z.1 z.2) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : X, ‖h‖ < δ → P h y := by
  -- First uniformize the neighborhood, then choose one metric ball inside it.
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hK.eventually_forall_of_forall_eventually hP)
  refine ⟨δ, hδ, ?_⟩
  intro y hy h hh
  exact hball (by simpa only [dist_zero_right] using hh) y hy

/-- Uniform proximity to a compact slice follows from continuity there.
The ambient parameter space need not be metrizable. -/
theorem eventually_forall_dist_lt {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PseudoMetricSpace Z] {g : X × Y → Z} {x : X} {K : Set Y}
    (hK : IsCompact K) (hg : ∀ y ∈ K, ContinuousAt g (x, y)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in 𝓝 x, ∀ y ∈ K, dist (g (x, y)) (g (z, y)) < c := by
  refine hK.eventually_forall_mem_of_continuousAt
    (fun z y => dist (g (x, y)) (g (z, y))) (Set.Iio c) (x₀ := x)
    (fun _ _ => Iio_mem_nhds (by simpa using hc)) ?_
  intro y hy
  have h : ContinuousAt (fun p : X × Y => g (x, p.2)) (x, y) :=
    (hg y hy).comp (x := (x, y)) (f := fun p : X × Y => (x, p.2)) (continuousAt_const.prodMk continuousAt_snd)
  exact h.dist (hg y hy)

variable {Y : Type u} {X : Type v} {Z : Type w}
variable [TopologicalSpace Y]
variable [NormedAddCommGroup X]
variable [NormedAddCommGroup Z]

/-- A function continuous along a compact fiber varies uniformly little in
the second coordinate on one common norm ball. -/
lemma exists_pos_forall_norm_sub_lt {g : Y × X → Z} {x : X} {K : Set Y}
    (hK : IsCompact K) (hg : ∀ y ∈ K, ContinuousAt g (y, x))
    {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ y ∈ K, ∀ h : X, ‖h‖ < δ → ‖g (y, x + h) - g (y, x)‖ < c := by
  have he : ∀ᶠ z in 𝓝 x, ∀ y ∈ K, ‖g (y, z) - g (y, x)‖ < c := by
    have he := hK.eventually_forall_dist_lt (g := g ∘ Prod.swap) (x := x)
      (fun y hy => (hg y hy).comp (x := (x, y)) (f := Prod.swap) continuous_swap.continuousAt) hc
    exact he.mono fun z hz y hy => by
      rw [← dist_eq_norm, dist_comm]
      exact hz y hy
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨δ, hδ, fun y hy h hh => hb (by simpa using hh : dist (x + h) x < δ) y hy⟩

end IsCompact
