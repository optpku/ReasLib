/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.GCD

/-!
# Greatest common divisors of integer coefficients

The coefficient gcd of an integer row vector divides every entry and is itself
an integer linear combination of the entries. The Bézout identity is obtained
by adjoining one coordinate at a time and applying the binary extended gcd
to that coordinate and the gcd of the tail. The module also defines the
associated normal form row, with the gcd in the first coordinate and zeros
elsewhere, and treats the empty row.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.5.
-/

@[expose] public section

namespace ReasLib.CoefficientGcd

open scoped BigOperators

variable {n : ℕ}

/-- The gcd of the coefficients of an integer row vector. -/
def coefficientGcd (a : Fin n → ℤ) : ℤ :=
  Finset.univ.gcd a

/-- The coefficient-gcd normal form row `(coefficientGcd a, 0, ..., 0)`, empty in dimension zero. -/
def normalFormRow (a : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ if j.1 = 0 then coefficientGcd a else 0

/-- On `Fin (n + 1)`, the coefficient-gcd normal form row is `Fin.cons (coefficientGcd a) 0`. -/
theorem normalFormRow_eq_cons (a : Fin (n + 1) → ℤ) :
    normalFormRow a =
      (Fin.cons (coefficientGcd a) (fun _ : Fin n ↦ 0) : Fin (n + 1) → ℤ) := by
  ext j
  cases j using Fin.cases with
  | zero =>
      simp [normalFormRow]
  | succ j =>
      simp [normalFormRow]

/-- For `n > 0`, the coefficient-gcd normal form row is the first basis row scaled by
`coefficientGcd a`. -/
theorem normalFormRow_eq_single (hn : 0 < n) (a : Fin n → ℤ) :
    normalFormRow a = Pi.single ⟨0, hn⟩ (coefficientGcd a) := by
  ext j
  by_cases hj : j = ⟨0, hn⟩
  · subst hj
    simp [normalFormRow]
  · have hj0 : j.1 ≠ 0 := by
      intro hj0
      apply hj
      exact Fin.ext hj0
    simp [normalFormRow, Pi.single, hj, hj0]

/-- Adjoining one head coordinate identifies the coefficient gcd with the
gcd of the new head entry and the old tail coefficient gcd. -/
theorem coefficientGcd_cons (x : ℤ) (xs : Fin n → ℤ) :
    coefficientGcd (Fin.cons x xs) = (Int.gcd x (coefficientGcd xs) : ℤ) := by
  have huniv :
      (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
    ext i
    cases i using Fin.cases <;> simp
  -- Rewrite the index set as the head and the image of the tail.
  rw [coefficientGcd, huniv, Finset.gcd_insert, Finset.gcd_image, coefficientGcd]
  change gcd x (Finset.univ.gcd xs) = (Int.gcd x (Finset.univ.gcd xs) : ℤ)
  exact (Int.coe_gcd _ _).symm

/-- Every coefficient of an integer row vector is divisible by `coefficientGcd a`. -/
theorem coefficientGcd_dvd (a : Fin n → ℤ) (i : Fin n) :
    coefficientGcd a ∣ a i := by
  -- Apply finset gcd divisibility at the chosen index.
  rw [coefficientGcd]
  exact Finset.gcd_dvd (by simp)

/-- A tail Bézout witness extends to one for a new head coordinate by the binary extended
gcd coefficients. -/
lemma exists_sum_mul_eq_coefficientGcd_cons
    (x : ℤ)
    (xs : Fin n → ℤ)
    (u : Fin n → ℤ)
    (hu : (∑ i : Fin n, xs i * u i) = coefficientGcd xs) :
    ∃ v : Fin (n + 1) → ℤ, (∑ i : Fin (n + 1), ((Fin.cons x xs : Fin (n + 1) → ℤ) i) * v i) =
      coefficientGcd (Fin.cons x xs) := by
  let v : Fin (n + 1) → ℤ :=
    Fin.cons (Int.gcdA x (coefficientGcd xs))
      (fun i ↦ Int.gcdB x (coefficientGcd xs) * u i)
  refine ⟨v, ?_⟩
  -- Split off the head term and factor out the common extended gcd coefficient.
  calc
    (∑ i : Fin (n + 1),
        ((Fin.cons x xs : Fin (n + 1) → ℤ) i) * v i) =
          x * Int.gcdA x (coefficientGcd xs) +
            ∑ i : Fin n, xs i * (Int.gcdB x (coefficientGcd xs) * u i) := by
              rw [Fin.sum_univ_succ]
              simp [v]
    _ =
          x * Int.gcdA x (coefficientGcd xs) +
            Int.gcdB x (coefficientGcd xs) * ∑ i : Fin n, xs i * u i := by
              congr 1
              calc
                ∑ i : Fin n, xs i * (Int.gcdB x (coefficientGcd xs) * u i)
                    =
                      ∑ i : Fin n, Int.gcdB x (coefficientGcd xs) * (xs i * u i) := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        ac_rfl
                _ = Int.gcdB x (coefficientGcd xs) * ∑ i : Fin n, xs i * u i := by
                      rw [Finset.mul_sum]
    _ =
          x * Int.gcdA x (coefficientGcd xs) +
            Int.gcdB x (coefficientGcd xs) * coefficientGcd xs := by
              rw [hu]
    _ = coefficientGcd (Fin.cons x xs) := by
          rw [coefficientGcd_cons, Int.gcd_eq_gcd_ab,
            mul_comm (Int.gcdB x (coefficientGcd xs)) (coefficientGcd xs)]

/-- The coefficient gcd is an integer linear combination of the coefficients. -/
theorem exists_sum_mul_eq_coefficientGcd (a : Fin n → ℤ) :
    ∃ u : Fin n → ℤ, (∑ i : Fin n, a i * u i) = coefficientGcd a := by
  induction n with
  | zero =>
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      -- The empty sum and empty gcd both vanish in dimension zero.
      simp [coefficientGcd]
  | succ n ih =>
      rcases ih (Fin.tail a) with ⟨u, hu⟩
      rcases exists_sum_mul_eq_coefficientGcd_cons (a 0) (Fin.tail a) u hu with ⟨v, hv⟩
      -- Decompose the vector into its head and tail and use the successor-step witness.
      refine ⟨v, ?_⟩
      simpa [Fin.cons_self_tail] using hv

/-- A nonzero integer row vector has nonzero coefficient gcd. -/
theorem coefficientGcd_ne_zero_of_nonzero (a : Fin n → ℤ) (ha : a ≠ 0) :
    coefficientGcd a ≠ 0 := by
  intro hg
  -- A vanishing gcd forces every coordinate to vanish.
  rw [coefficientGcd, Finset.gcd_eq_zero_iff] at hg
  apply ha
  funext i
  exact hg i (by simp)

end ReasLib.CoefficientGcd

end
