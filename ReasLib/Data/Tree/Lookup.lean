module

public import Mathlib.Data.Nat.Notation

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
