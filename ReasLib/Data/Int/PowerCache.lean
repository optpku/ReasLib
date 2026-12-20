/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.SplitIfs

/-!
# Certified caches for integer powers

A finite prefix of a power table is certified by its initial value of one and
the recurrence that multiplies each entry by the base. Validity is decidable,
and a valid table agrees with exponentiation through the inclusive cache bound.
`Int.cachedPower` reads the table within that bound and uses exponentiation
beyond it.
-/

@[expose] public section

namespace Int

/-- A cache for powers of `a` through index `N` satisfies the initial value `f 0 = 1`
and the recurrence `f (m + 1) = f m * a` for every `m < N`. -/
def PowerCacheValid (f : ℕ → ℤ) (a : ℤ) (N : ℕ) : Prop :=
  f 0 = 1 ∧ ∀ m : Fin N, f (m.val + 1) = f m * a

/-- Decide validity by checking the initial value and the finite family of recurrence equalities. -/
instance instDecidablePowerCacheValid (f : ℕ → ℤ) (a : ℤ) (N : ℕ) :
    Decidable (PowerCacheValid f a N) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A valid cache agrees with powers of `a` at every index up to and including `N`. -/
theorem PowerCacheValid.eq_pow {f : ℕ → ℤ} {a : ℤ} {N : ℕ} (h : PowerCacheValid f a N)
    {m : ℕ} (hm : m ≤ N) : f m = a ^ m := by
  induction m with
  | zero => simpa using h.1
  | succ m ih => rw [h.2 ⟨m, by omega⟩, pow_succ, ih (by omega)]

/-- Read `f m` through the inclusive bound `N` and compute `a ^ m` beyond it. -/
def cachedPower (f : ℕ → ℤ) (a : ℤ) (N m : ℕ) : ℤ :=
  if m ≤ N then f m else a ^ m

/-- A valid cache with the power fallback computes `a ^ m` at every index `m`. -/
theorem cachedPower_sound {f : ℕ → ℤ} {a : ℤ} {N : ℕ} (h : PowerCacheValid f a N)
    (m : ℕ) : cachedPower f a N m = a ^ m := by
  unfold cachedPower
  split_ifs with hm
  · exact h.eq_pow hm
  · rfl

end Int
