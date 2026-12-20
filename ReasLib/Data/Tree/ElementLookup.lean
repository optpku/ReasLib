/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Tree.Lookup
public import Mathlib.Data.List.GetD

/-!
# Element lookup in binary trees

Flattening a lookup tree lists its leaf values from left to right. The
validity check verifies recursively that each node stores the number of
leaves in its left subtree as its split index. At every in-bounds index of
a valid tree, lookup agrees with lookup in the flattened list.
-/

@[expose] public section

namespace LookupTree

/-- List the leaf values in left-to-right order, with one entry per leaf. -/
def flattenElements {α : Type} : LookupTree α → List α
  | .leaf a => [a]
  | .node _ left right => flattenElements left ++ flattenElements right

/-- Every leaf is valid. At each node, the split equals the number of leaves in the
left subtree, and both subtrees are valid. -/
def validElements {α : Type} : LookupTree α → Prop
  | .leaf _ => True
  | .node split left right =>
      (flattenElements left).length = split ∧ validElements left ∧ validElements right

/-- Decide element validity by checking each split against the flattened left length
and combining the recursive decisions for both subtrees. -/
def validElementsDecidable {α : Type} : (t : LookupTree α) → Decidable (validElements t)
  | .leaf _ => inferInstanceAs (Decidable True)
  | .node split left right =>
      @instDecidableAnd ((flattenElements left).length = split)
        (validElements left ∧ validElements right) (Nat.decEq _ _)
        (@instDecidableAnd (validElements left) (validElements right)
          (validElementsDecidable left) (validElementsDecidable right))

/-- Element validity is decidable by recursive split checks. -/
instance instDecidableValidElements {α : Type} (t : LookupTree α) : Decidable (validElements t) :=
  validElementsDecidable t

/-- At an index below the flattened length of a valid element tree, tree lookup
agrees with list lookup at the same index and any fallback. -/
theorem get_eq_getD_flattenElements {α : Type} (t : LookupTree α) (ht : validElements t)
    (i : ℕ) (hi : i < (flattenElements t).length) (fallback : α) :
    t.get i = (flattenElements t).getD i fallback := by
  induction t generalizing i with
  | leaf a =>
    have hi0 : i = 0 := by change i < 1 at hi; omega
    simp only [hi0, LookupTree.get, flattenElements, List.getD_cons_zero]
  | node split left right ihl ihr =>
    obtain ⟨hlen, hl, hr⟩ := ht
    change i < (flattenElements left ++ flattenElements right).length at hi
    rw [List.length_append] at hi
    change (if i < split then left.get i else right.get (i - split)) =
      (flattenElements left ++ flattenElements right).getD i fallback
    by_cases hleft : i < (flattenElements left).length
    · rw [ite_eq_left (by omega), ihl hl i hleft]
      exact (List.getD_append _ _ fallback i hleft).symm
    · have hright : (flattenElements left).length ≤ i := by omega
      rw [ite_eq_right (by omega), ← hlen]
      rw [ihr hr _ (by omega)]
      exact (List.getD_append_right _ _ fallback i hright).symm

end LookupTree
