/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.Int.Basic

/-!
# Greatest common divisors of finite integer families

The gcd of an integer tuple is the natural-number gcd of the absolute values
of its coordinates. It divides each coordinate and is divisible by every
common natural divisor. It vanishes exactly on the zero tuple, and the
coordinates are relatively prime exactly when the gcd is one.

The module defines coordinatewise division by the gcd and relates the gcd of
the absolute values in the natural numbers to the corresponding gcd in the integers.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.5.
-/

public section

namespace IntegerFamily

/-- For a finite integer family, the gcd is the gcd of the natural absolute values of its coordinates. -/
@[expose] public def gcd {n : ℕ} (a : Fin n → ℤ) : ℕ :=
  Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (a i))

/-- Normalize an integer row by taking the Euclidean quotient of each coordinate by the gcd
of the coordinate absolute values. This uses integer division on every row, including zero. -/
@[expose] public def normalizeByGcd {n : ℕ} (a : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ a i / gcd a

/-- A finite integer family is relatively prime when its gcd equals one. -/
public def relativelyPrime {n : ℕ} (a : Fin n → ℤ) : Prop :=
  gcd a = 1

/-- The gcd of a finite integer family divides each coordinate. -/
public theorem gcd_dvd {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
    ((gcd a : ℕ) : ℤ) ∣ a i := by
  rw [Int.natCast_dvd, gcd]
  exact Finset.gcd_dvd (Finset.mem_univ i)

/-- Any natural number whose cast divides every coordinate divides the family gcd. -/
public theorem dvd_gcd {n : ℕ} (a : Fin n → ℤ) {d : ℕ}
    (hd : ∀ i : Fin n, (d : ℤ) ∣ a i) :
    d ∣ gcd a := by
  rw [gcd]
  apply Finset.dvd_gcd
  intro i _
  exact Int.natCast_dvd.mp (hd i)

/-- The gcd of a finite integer family is zero exactly when the family is zero. -/
public theorem gcd_eq_zero_iff {n : ℕ} (a : Fin n → ℤ) :
    gcd a = 0 ↔ a = 0 := by
  rw [gcd, Finset.gcd_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h]
    exact Int.natAbs_zero

/-- For a nonzero finite integer family, the gcd is positive, divides every coordinate, and is maximal among positive natural common divisors. -/
public theorem gcd_spec {n : ℕ} (a : Fin n → ℤ) (ha : a ≠ 0) :
    0 < gcd a ∧
      (∀ i : Fin n, ((gcd a : ℕ) : ℤ) ∣ a i) ∧
      ∀ d : ℕ, 0 < d → (∀ i : Fin n, (d : ℤ) ∣ a i) → d ≤ gcd a := by
  have hgcd_ne : gcd a ≠ 0 := fun hgcd ↦ ha ((gcd_eq_zero_iff a).mp hgcd)
  have hgcd_pos : 0 < gcd a := Nat.pos_of_ne_zero hgcd_ne
  refine ⟨hgcd_pos, gcd_dvd a, ?_⟩
  intro d _ hd
  exact Nat.le_of_dvd hgcd_pos (dvd_gcd a hd)

/-- Relative primality of a finite integer family is equivalent to its gcd being one. -/
public theorem relativelyPrime_iff {n : ℕ} (a : Fin n → ℤ) :
    relativelyPrime a ↔ gcd a = 1 := by
  rfl

/-- The finite gcd of a natural-valued family, computed after casting its values to `ℤ`,
equals the cast of its gcd computed in `ℕ`. -/
theorem finset_gcd_natCast
    {n : ℕ} (s : Finset (Fin n))
    (f : Fin n → ℕ) :
    s.gcd (fun i ↦ (f i : ℤ)) = ((Finset.gcd s f : ℕ) : ℤ) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s _ hs
    rw [Finset.gcd_insert, Finset.gcd_insert, hs, ← Int.coe_gcd, Int.gcd_natCast_natCast]
    rfl

/-- The gcd in `ℤ` of the coordinate absolute values of an integer vector is the cast of
the gcd of those absolute values in `ℕ`. -/
theorem finset_gcd_natAbs_natCast
    {n : ℕ} (π : Fin n → ℤ) :
    Finset.univ.gcd (fun i : Fin n ↦ ((π i).natAbs : ℤ)) =
      ((Finset.gcd Finset.univ (fun i : Fin n ↦ Int.natAbs (π i)) : ℕ) : ℤ) := by
  simpa using
    IntegerFamily.finset_gcd_natCast (n := n) Finset.univ (fun i : Fin n ↦ Int.natAbs (π i))

end IntegerFamily

end
