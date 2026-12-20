/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Zero padding of finite tuples

`Fin.zeroPadDouble` extends a tuple of length `n` to length `2 * n`
by appending `n` zeros. Under the indexing equivalence with
`Fin n ⊕ Fin n`, it is the function with the original tuple on the
left summand and the zero function on the right.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 5.
-/

public section

universe u

namespace Fin

variable {α : Type u} [Zero α]

/-- The length-`2 * n` zero-padding of `v`, with `v` on the first `n` entries
and `0` on the remaining `n` entries. -/
@[expose] def zeroPadDouble (n : ℕ) (v : Fin n → α) : Fin (2 * n) → α :=
  fun i ↦
    if hlt : (i : ℕ) < n then
      v ⟨i, hlt⟩
    else
      0

/-- An entry of the doubled zero-padded vector is the original entry of `v` at indices
below `n`, and zero at every other index. -/
theorem zeroPadDouble_apply (n : ℕ) (v : Fin n → α) (i : Fin (2 * n)) :
    zeroPadDouble n v i =
      if hlt : (i : ℕ) < n then
        v ⟨i, hlt⟩
      else
        0 := by
  rfl

/-- Under the `finSumFinEquiv.symm` reindexing, the
zero-padded vector `Fin.zeroPadDouble n v` is exactly the block vector
`Sum.elim v 0`. -/
theorem zeroPadDouble_reindex_eq_sumElim (n : ℕ) (v : Fin n → α) :
    (fun x : Fin n ⊕ Fin n ↦
      Fin.zeroPadDouble n v
        (((finCongr (two_mul n)).trans finSumFinEquiv.symm).symm x)) =
      Sum.elim v 0 := by
  -- Reindexing splits the padded vector into its original part and the zero tail.
  ext x
  cases x with
  | inl i =>
      simp [Fin.zeroPadDouble_apply]
  | inr i =>
      simp [Fin.zeroPadDouble_apply]

end Fin
