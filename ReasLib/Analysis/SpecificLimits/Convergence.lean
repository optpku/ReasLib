/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Pointwise and uniform convergence

This module defines pointwise and uniform convergence for sequences of
functions taking values in a metric space, using the natural-number filter
`atTop`. Uniform convergence implies pointwise convergence, and both
notions are preserved under restriction to an arbitrary subset.

## References

* Terence Tao, *Analysis II*, Section 3.2.
-/

@[expose] public section

open scoped Topology

/-- A sequence of functions converges pointwise when each pointwise sequence tends to its limit. -/
def PointwiseConvergent {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ x : X, Filter.Tendsto (fun n : ℕ => f n x) Filter.atTop (𝓝 (g x))

/-- A sequence of functions converges uniformly when it tends uniformly at the natural-number filter. -/
def UniformlyConvergent {X Y : Type*} [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) : Prop :=
  TendstoUniformly f g Filter.atTop

/-- Uniform convergence implies pointwise convergence for metric spaces. -/
theorem uniformlyConvergent_implies_pointwiseConvergent
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : ℕ → X → Y) (g : X → Y) :
    UniformlyConvergent f g → PointwiseConvergent f g := by
  intro hU
  dsimp [UniformlyConvergent, PointwiseConvergent] at *
  intro x
  simpa using
    (TendstoUniformly.tendsto_at
      (F := f) (f := g) (p := Filter.atTop) hU x)

/-- Pointwise and uniform convergence restrict from a space to any subtype subset. -/
theorem convergence_restrict_subset
    {X Y : Type*} [MetricSpace Y] (E : Set X)
    (f : ℕ → X → Y) (g : X → Y) :
    (PointwiseConvergent f g →
        PointwiseConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) ∧
      (UniformlyConvergent f g →
        UniformlyConvergent (X := {x : X // x ∈ E}) (Y := Y)
          (fun n x => f n x) (fun x => g x)) := by
  refine And.intro ?hpoint ?hunif
  · intro hpoint
    dsimp [PointwiseConvergent] at hpoint ⊢
    intro x
    exact hpoint x
  · intro hunif
    dsimp [UniformlyConvergent] at hunif ⊢
    refine (Metric.tendstoUniformly_iff).2 ?_
    have hunif' := (Metric.tendstoUniformly_iff).1 hunif
    intro ε hε
    refine Filter.Eventually.mono (hunif' ε hε) ?_
    intro n hn x
    exact hn x
