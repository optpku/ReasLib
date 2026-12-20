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
# Lookup in a tree of list chunks

The leaves of a lookup tree can store lists that flatten from left to right. The
validity predicate checks that each chunk has at most 32 entries and that each
split agrees with the flattened length of the left subtree in blocks of 32.

Chunk lookup uses the quotient and remainder of an index modulo 32 to select the
leaf and the entry within it. For a valid tree, lookup at an in-bounds index agrees
with lookup in the flattened list.
-/

@[expose] public section

namespace LookupTree

/-- Concatenate the leaf lists from left to right. A balanced tree can provide
shallow lookup paths while retaining the original chunks at its leaves. -/
def flattenChunks {α : Type} : LookupTree (List α) → List α
  | .leaf xs => xs
  | .node _ left right => flattenChunks left ++ flattenChunks right

/-- Each leaf has length at most 32. At each node, the flattened left subtree has
length 32 times the split, and both subtrees satisfy the same conditions. -/
def validChunks {α : Type} : LookupTree (List α) → Prop
  | .leaf xs => xs.length ≤ 32
  | .node split left right =>
      (flattenChunks left).length = 32 * split ∧ validChunks left ∧ validChunks right

/-- Decide chunk validity recursively by comparing leaf and subtree lengths and
combining the decisions at each split. -/
def validChunksDecidable {α : Type} :
    (t : LookupTree (List α)) → Decidable (validChunks t)
  | .leaf xs => inferInstanceAs (Decidable (xs.length ≤ 32))
  | .node split left right =>
      @instDecidableAnd ((flattenChunks left).length = 32 * split)
        (validChunks left ∧ validChunks right) (Nat.decEq _ _)
        (@instDecidableAnd (validChunks left) (validChunks right)
          (validChunksDecidable left) (validChunksDecidable right))

/-- Chunk validity is decidable by the recursive length checks. -/
instance instDecidableValidChunks {α : Type} (t : LookupTree (List α)) : Decidable (validChunks t) :=
  validChunksDecidable t

/-- Use the quotient of the index by 32 to select a leaf and the remainder to index
its list, returning the supplied fallback on an out-of-bounds list index. -/
def chunkLookup {α : Type} (t : LookupTree (List α)) (i : ℕ) (fallback : α) : α :=
  (t.get (i / 32)).getD (i % 32) fallback

/-- For a valid chunk tree and an index strictly below its flattened length, chunk lookup
agrees with lookup in the flattened list at the same index and with the same fallback.
Thus tree routing can reduce lookup cost while preserving the indexed values. -/
theorem chunkLookup_eq_getD {α : Type} (t : LookupTree (List α))
    (ht : validChunks t) (i : ℕ) (hi : i < (flattenChunks t).length) (fallback : α) :
    chunkLookup t i fallback = (flattenChunks t).getD i fallback := by
  induction t generalizing i with
  | leaf xs =>
    have hlen : xs.length ≤ 32 := ht
    have him : i % 32 = i := Nat.mod_eq_of_lt (by change i < xs.length at hi; omega)
    simp only [chunkLookup, LookupTree.get, flattenChunks, him]
  | node split left right ihl ihr =>
    obtain ⟨hlen, hleft, hright⟩ := ht
    change i < (flattenChunks left ++ flattenChunks right).length at hi
    rw [List.length_append] at hi
    by_cases hilt : i < (flattenChunks left).length
    · have hsplit : i / 32 < split := by omega
      change (if i / 32 < split then left.get (i / 32)
        else right.get (i / 32 - split)).getD (i % 32) fallback = _
      rw [ite_eq_left hsplit]
      change chunkLookup left i fallback =
        (flattenChunks left ++ flattenChunks right).getD i fallback
      rw [ihl hleft i hilt]
      exact (List.getD_append _ _ fallback i hilt).symm
    · have hile : (flattenChunks left).length ≤ i := by omega
      have hsplit : ¬ i / 32 < split := by omega
      have hbound : i - (flattenChunks left).length < (flattenChunks right).length := by omega
      have hdiv : (i - (flattenChunks left).length) / 32 = i / 32 - split := by omega
      have hmod : (i - (flattenChunks left).length) % 32 = i % 32 := by omega
      change (if i / 32 < split then left.get (i / 32)
        else right.get (i / 32 - split)).getD (i % 32) fallback = _
      rw [ite_eq_right hsplit, ← hdiv, ← hmod]
      change chunkLookup right (i - (flattenChunks left).length) fallback =
        (flattenChunks left ++ flattenChunks right).getD i fallback
      rw [ihr hright _ hbound]
      exact (List.getD_append_right _ _ fallback i hile).symm

end LookupTree
