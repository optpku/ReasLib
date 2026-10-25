/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Data.Real.Basic

/-!
# Contractions of metric spaces

Contraction, strict contraction, and contraction-constant predicates for self-maps of
metric spaces.
-/

universe u

/-- A self-map `f : X → X` of a metric space is a contraction if it is 1-Lipschitz,
i.e. `dist (f x) (f y) ≤ dist x y` for all `x y : X`. -/
@[expose] public def IsContraction {X : Type u} [MetricSpace X] (f : X → X) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ dist x y

/-- A self-map `f : X → X` of a metric space is a strict contraction if it has a
contraction constant `c` with `0 < c < 1`. -/
@[expose] public def IsStrictContraction {X : Type u} [MetricSpace X] (f : X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-- A real number `c` is a contraction constant of a self-map `f : X → X` of a metric
space if `0 < c < 1` and `dist (f x) (f y) ≤ c * dist x y` for all `x y : X`. -/
@[expose] public def IsContractionConstant {X : Type u} [MetricSpace X] (f : X → X) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y
