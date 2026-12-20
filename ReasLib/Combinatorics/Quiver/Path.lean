/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Circuits and shortest paths with an arc bound

This file defines circuits, the absence of negative-weight circuits, and
shortest paths with a bound on the number of arcs. A shortest path minimizes
the sum of its arc weights among paths with the same endpoints and within
the bound. The canonical quiver of a digraph gives its directed paths and
their additive weights.

When the weight order permits cancellation, removing the final arc of a
shortest path with bound `k` gives a shortest path to the preceding vertex
with bound `k - 1`.
-/

public section

open Quiver
open Quiver.Path

universe u v

namespace Quiver.Path

/-- A closed quiver path is a circuit when it is nonempty and does not repeat a vertex away from its basepoint. -/
def IsCircuit
    {V : Type u} [Quiver V] {v : V}
    (P : Path v v) : Prop :=
  P.length ≠ 0 ∧ List.Nodup P.toList

/-- A path is shortest among all paths with at most `k` arcs when it satisfies the arc bound and no competing path with at most `k` arcs has smaller additive length. -/
def IsShortestPathOfCardinalityAtMost
    {V : Type u} [Quiver V]
    {R : Type v} [Preorder R] [AddMonoid R]
    {s t : V}
    (P : Path s t)
    (ℓ : ∀ {u v : V}, (u ⟶ v) → R)
    (k : ℕ) : Prop :=
  P.length ≤ k ∧
    ∀ Q : Path s t,
      Q.length ≤ k → addWeight ℓ P ≤ addWeight ℓ Q

end Quiver.Path

namespace Quiver

/-- A weighted quiver has no negative-length circuit if every circuit has nonnegative additive length. -/
def HasNoNegativeLengthCircuit
    {V : Type u} [Quiver V]
    {R : Type v} [Preorder R] [AddMonoid R]
    (ℓ : ∀ {u v : V}, (u ⟶ v) → R) : Prop :=
  ∀ ⦃v : V⦄ (P : Path v v),
    P.IsCircuit → 0 ≤ addWeight ℓ P

end Quiver

namespace Digraph

variable {V : Type u}

/-- The canonical edge type of a digraph, viewed as quiver arrows. -/
abbrev Edge (D : Digraph V) (u v : V) := PLift (D.Adj u v)

/-- The canonical quiver underlying a digraph. -/
abbrev toQuiver (D : Digraph V) : Quiver V where
  Hom u v := D.Edge u v

/-- The directed-path type of a digraph, via its canonical quiver view. -/
abbrev Path (D : Digraph V) (u v : V) := @Quiver.Path V D.toQuiver u v

/-- A closed directed path in a digraph is a circuit when it is one in the canonical quiver view. -/
abbrev Path.IsCircuit {D : Digraph V} {u : V} (P : D.Path u u) : Prop :=
  @Quiver.Path.IsCircuit V D.toQuiver u P

/-- The additive length of a directed digraph path, computed in the canonical quiver view. -/
abbrev Path.addWeight
    {R : Type v} [AddMonoid R]
    {D : Digraph V} {u v : V}
    (P : D.Path u v)
    (ℓ : ∀ {x y : V}, D.Edge x y → R) : R :=
  @Quiver.Path.addWeight V D.toQuiver R _ ℓ _ _ P

/-- A weighted digraph has no negative-length circuit when its canonical quiver view does. -/
def HasNoNegativeLengthCircuit
    {R : Type v} [Preorder R] [AddMonoid R]
    (D : Digraph V)
    (ℓ : ∀ {u v : V}, D.Edge u v → R) : Prop :=
  ∀ ⦃v : V⦄ (P : D.Path v v),
    P.IsCircuit → 0 ≤ P.addWeight ℓ

/-- A weighted digraph has no negative-length circuit if and only if every closed directed path
that is a circuit has nonnegative additive length. -/
theorem hasNoNegativeLengthCircuit_iff
    {R : Type v} [Preorder R] [AddMonoid R]
    (D : Digraph V)
    (ℓ : ∀ {u v : V}, D.Edge u v → R) :
    D.HasNoNegativeLengthCircuit ℓ ↔
      ∀ ⦃v : V⦄ (P : D.Path v v), P.IsCircuit → 0 ≤ P.addWeight ℓ :=
  Iff.rfl

end Digraph

namespace Quiver.Path

/-- If a path obtained by appending one final arc has cardinality at most `k`, its prefix has cardinality at most `k - 1`. -/
lemma prefix_length_le_pred_of_cons_bound
    {V : Type u} [Quiver V] {k : ℕ} {s u v : V}
    (P' : Path s u) (uv : u ⟶ v)
    (h_cons : (P'.cons uv).length ≤ k) : P'.length ≤ k - 1 := by
  have hsucc : P'.length.succ ≤ k := by simpa using h_cons
  exact Nat.le_pred_of_lt (Nat.lt_of_succ_le hsucc)

/-- Appending a fixed final arc preserves a cardinality bound when the prefix has cardinality at most `k - 1` and `k` is positive. -/
lemma cons_length_le_of_pred_bound
    {V : Type u} [Quiver V] {k : ℕ} {s u v : V}
    (Q : Path s u) (uv : u ⟶ v) (hk : 0 < k)
    (hQ : Q.length ≤ k - 1) : (Q.cons uv).length ≤ k := by
  have hsucc : Q.length.succ ≤ k := by
    exact Nat.succ_le_of_lt <| lt_of_le_of_lt hQ <| Nat.sub_lt hk (by simp)
  simpa using hsucc

/-- If two paths ending with the same final arc are ordered by additive weight, their prefixes are ordered by additive weight as well. -/
lemma prefix_weight_le_of_appended_weight_le
    {V : Type u} [Quiver V]
    {R : Type v} [AddCommMonoid R] [Preorder R] [IsOrderedCancelAddMonoid R]
    (ℓ : ∀ {x y : V}, (x ⟶ y) → R) {s u v : V}
    (P' Q : Path s u) (uv : u ⟶ v)
    (h_cons : addWeight ℓ (P'.cons uv) ≤ addWeight ℓ (Q.cons uv)) :
    addWeight ℓ P' ≤ addWeight ℓ Q := by
  rw [addWeight_cons, addWeight_cons] at h_cons
  exact IsOrderedCancelAddMonoid.le_of_add_le_add_right (ℓ uv) _ _ h_cons

/-- If a shortest path ending in one arc has cardinality at most `k`, its prefix is shortest among paths with cardinality at most `k - 1`. -/
theorem prefix_of_bounded_shortest_path_is_bounded_shortest_path
    {V : Type u} [Quiver V]
    {R : Type v} [AddCommMonoid R] [Preorder R] [IsOrderedCancelAddMonoid R]
    (ℓ : ∀ {x y : V}, (x ⟶ y) → R) {k : ℕ} {s u v : V}
    (P' : Path s u) (uv : u ⟶ v)
    (hP : (P'.cons uv).IsShortestPathOfCardinalityAtMost ℓ k) :
    P'.IsShortestPathOfCardinalityAtMost ℓ (k - 1) := by
  rcases hP with ⟨hP_length, hP_shortest⟩
  have hk : 0 < k := by
    have hlen : 0 < (P'.cons uv).length := by simp
    exact lt_of_lt_of_le hlen hP_length
  refine ⟨?_, ?_⟩
  · exact prefix_length_le_pred_of_cons_bound P' uv hP_length
  · intro Q hQ_length
    have hQ_cons_length : (Q.cons uv).length ≤ k := by
      exact cons_length_le_of_pred_bound Q uv hk hQ_length
    have h_cons_weight : addWeight ℓ (P'.cons uv) ≤ addWeight ℓ (Q.cons uv) := by
      exact hP_shortest (Q.cons uv) hQ_cons_length
    exact prefix_weight_le_of_appended_weight_le ℓ P' Q uv h_cons_weight

end Quiver.Path
