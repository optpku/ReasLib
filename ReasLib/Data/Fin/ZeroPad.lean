module

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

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
