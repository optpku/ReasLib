/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.ConditionallyCompleteLattice.Defs

/-!
# Pointwise suprema over an index subset

`pointwiseSupremumOn Δ φ` forms a function by taking, at each point `x`,
the set supremum of the values `φ x y` for indices `y ∈ Δ`. The evaluation
lemma rewrites application of this function to the supremum of the image
of `Δ` under the corresponding slice.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 3.
-/

@[expose] public section

universe u v w

/-- The pointwise supremum over a parameter subset `Δ` of an indexed family of functions on `X`. -/
noncomputable def pointwiseSupremumOn
    {ι : Type u} {X : Type v} {α : Type w} [ConditionallyCompleteLattice α]
    (Δ : Set ι) (φ : X → ι → α) : X → α :=
  fun x ↦ sSup ((fun y ↦ φ x y) '' Δ)

/-- Evaluating `pointwiseSupremumOn Δ φ` at `x` gives the defining supremum of the slice
`y ↦ φ x y` over `Δ`. -/
@[simp] theorem pointwiseSupremumOn_apply
    {ι : Type u} {X : Type v} {α : Type w} [ConditionallyCompleteLattice α]
    {Δ : Set ι} {φ : X → ι → α} {x : X} :
    pointwiseSupremumOn Δ φ x = sSup ((fun y ↦ φ x y) '' Δ) :=
  rfl
