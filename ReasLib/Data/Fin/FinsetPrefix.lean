/-
Project credit: https://github.com/TropicalFatFish/ReasBook-integer-programming
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Prefixes of a finite ordinal

The cutoff is a natural number. It may exceed the dimension, in which case
the prefix contains every index. Greedy chains and cover inequalities use
this convention at both endpoints.
-/

namespace Finset

variable {n : ℕ}

/-- The indices of `Fin n` with zero-based value below `k`. -/
@[expose] public def finPrefix (k : ℕ) : Finset (Fin n) :=
  univ.filter fun i ↦ i.val < k

/-- Membership in a prefix is determined by the natural value of the index. -/
@[simp] public theorem mem_finPrefix {k : ℕ} {i : Fin n} :
    i ∈ finPrefix k ↔ i.val < k := by
  simp [finPrefix]

/-- A prefix of length at most the dimension has exactly that many elements. -/
public theorem card_finPrefix (t : ℕ) (ht : t ≤ n) :
    (finPrefix (n := n) t).card = t := by
  simpa [finPrefix, Nat.min_eq_right ht] using
    (Fin.card_filter_val_lt (n := n) (m := t))

end Finset
