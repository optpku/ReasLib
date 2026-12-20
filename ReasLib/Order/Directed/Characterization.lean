/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Order.Directed

/-!
# Directed preorders

On a nonempty type, a reflexive and transitive relation in which every pair has a
common upper bound is a directed preorder. The characterization packages reflexivity
and transitivity into `IsPreorder` while keeping directedness as a separate hypothesis.
-/

@[expose] public section

universe u

/-- A relation is directed on a nonempty type exactly when it is reflexive,
    transitive, and directed, equivalently when it is a directed preorder. -/
theorem isDirectedSet_iff {α : Type u} {r : α → α → Prop} :
    (Nonempty α ∧ Std.Refl r ∧ IsTrans α r ∧ IsDirected α r) ↔
      Nonempty α ∧ IsPreorder α r ∧ IsDirected α r := by
  constructor
  · rintro ⟨hα, hrefl, htrans, hdir⟩
    exact ⟨hα, @IsPreorder.mk α r hrefl htrans, hdir⟩
  · rintro ⟨hα, hpre, hdir⟩
    exact ⟨hα, hpre.toRefl, hpre.toIsTrans, hdir⟩
