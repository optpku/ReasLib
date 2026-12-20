/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.Notation

/-!
# Binary lookup trees

A `LookupTree` stores values at its leaves and natural-number split indices at its
internal nodes. Lookup keeps the index on the left branch and subtracts the split
on the right branch. Its reduction follows one branch at each split, so a
balanced tree gives logarithmic lookup depth in the number of leaves. The module
also defines a recursive leaf count.
-/

@[expose] public section

/-- A table with values at leaves and natural-number splits at internal nodes.
Balanced constant tables have logarithmic lookup depth in kernel reduction. -/
inductive LookupTree (α : Type)
  | leaf (value : α)
  | node (split : ℕ) (left right : LookupTree α)

/-- A leaf returns its value at every index. A node looks up `k` on the left if it is below
the split, and otherwise looks up `k - split` on the right. -/
def LookupTree.get {α : Type} : LookupTree α → ℕ → α
  | .leaf value, _ => value
  | .node split left right, k =>
      if k < split then left.get k else right.get (k - split)

/-- Count the leaves by summing the counts of the two subtrees at each node.
The stored values and split indices do not affect the count. -/
def LookupTree.leafCount {α : Type} : LookupTree α → ℕ
  | .leaf _ => 1
  | .node _ left right => left.leafCount + right.leafCount
