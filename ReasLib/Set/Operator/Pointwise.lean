/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Basic.Real.Basic
public import ReasLib.Set.Graph

/-!
# Pointwise linear combinations of set-valued operators

For operators with values in subsets of a real module, the value of `A + r • B`
at `x` is the Minkowski sum of `A x` and `r • B x`. Its graph consists of pairs
`(x, u + r • v)` formed from graph points of `A` and `B` with the same first
coordinate. Its domain is the intersection of the two domains, since a value
can be formed exactly when both input value sets are nonempty.
-/

open scoped Pointwise

public section

universe u v

namespace SetValuedOperator

variable {X : Type u} {Y : Type v} [AddCommGroup Y] [Module ℝ Y]

/-- Evaluating the pointwise linear combination `A + c • B` of two set-valued operators
into a real module at `x` gives the Minkowski sum of `A x` and the scaled set `c • B x`. -/
@[simp] theorem add_smul_apply (A B : SetValuedOperator X Y) (c : ℝ) (x : X) :
    (A + c • B) x = A x + c • B x :=
  rfl

/-- Membership in `(A + r • B) x` means being representable as `u + r • v` with
`u ∈ A x` and `v ∈ B x`. -/
theorem mem_add_smul_iff (A B : SetValuedOperator X Y) (r : ℝ) (x : X) (w : Y) :
    w ∈ (A + r • B) x ↔ ∃ u ∈ A x, ∃ v ∈ B x, w = u + r • v := by
  constructor
  · intro hw
    -- Expand membership in the pointwise sum, then unpack the scalar-multiple witness.
    rw [add_smul_apply, Set.mem_add] at hw
    rcases hw with ⟨u, hu, z, hz, huz⟩
    rw [Set.mem_smul_set] at hz
    rcases hz with ⟨v, hv, hvz⟩
    refine ⟨u, hu, v, hv, ?_⟩
    simpa [hvz] using huz.symm
  · rintro ⟨u, hu, v, hv, rfl⟩
    -- Rebuild membership by choosing `u` from `A x` and `r • v` from `r • B x`.
    rw [add_smul_apply, Set.mem_add]
    refine ⟨u, hu, r • v, ?_, rfl⟩
    rw [Set.mem_smul_set]
    exact ⟨v, hv, rfl⟩

/-- `(A + r • B) x` is nonempty exactly when both input value sets
are nonempty. -/
-- Proof sketch: convert nonemptiness to a witness in the linear combination, use
-- `mem_add_smul_iff` to extract witnesses in `A x` and `B x`, and reverse the argument
-- by building the element `u + r • v`.
private lemma add_smul_nonempty_iff
    (A B : SetValuedOperator X Y) (r : ℝ) (x : X) :
    ((A + r • B) x).Nonempty ↔ (A x).Nonempty ∧ (B x).Nonempty := by
  constructor
  · rintro ⟨w, hw⟩
    -- Any witness in the linear combination decomposes into witnesses from both source sets.
    rw [mem_add_smul_iff] at hw
    rcases hw with ⟨u, hu, v, hv, _⟩
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    -- Given witnesses in both source sets, their linear combination is a witness upstairs.
    refine ⟨u + r • v, ?_⟩
    rw [mem_add_smul_iff]
    exact ⟨u, hu, v, hv, rfl⟩

/-- The graph of the pointwise linear combination `A + λ B` consists of the
pairs `(x, u + λ • v)` coming from matching graph points of `A` and `B`. -/
-- Use `Set.ext` and reduce graph membership to value-set membership via
-- `SetValuedOperator.mem_graph`, then apply `mem_add_smul_iff`.
theorem graph_add_smul (A B : SetValuedOperator X Y) (r : ℝ) :
    (A + r • B).graph =
      { xw | ∃ u v, (xw.1, u) ∈ A.graph ∧ (xw.1, v) ∈ B.graph ∧ xw.2 = u + r • v } := by
  apply Set.ext
  rintro ⟨x, w⟩
  constructor
  · intro hxw
    -- A graph point is exactly a point whose second coordinate lies in the combined value set.
    rw [mem_graph, mem_add_smul_iff] at hxw
    rcases hxw with ⟨u, hu, v, hv, hEq⟩
    exact ⟨u, v, (mem_graph A x u).2 hu, (mem_graph B x v).2 hv, hEq⟩
  · intro hxw
    -- Conversely, the witness description gives membership in the value set, hence in the graph.
    rcases hxw with ⟨u, v, hu, hv, hEq⟩
    rw [mem_graph, mem_add_smul_iff]
    exact ⟨u, (mem_graph A x u).1 hu, v, (mem_graph B x v).1 hv, hEq⟩

/-- The domain of the pointwise linear combination `A + λ B` is
`A.dom ∩ B.dom`. -/
@[simp] theorem dom_add_smul (A B : SetValuedOperator X Y) (r : ℝ) :
    (A + r • B).dom = A.dom ∩ B.dom := by
  ext x
  rw [Set.mem_inter_iff, mem_dom, mem_dom, mem_dom]
  rw [add_smul_nonempty_iff]

end SetValuedOperator
