/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.MixedInteger
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parity of integer vectors

Reducing each coordinate modulo two gives a parity signature. Integer
vectors with the same signature have an integer midpoint, and an
injective family of signatures in dimension `n` has at most `2^n`
members.

In the plane, four lattice points with nonintegral pairwise midpoints
occupy the four distinct parity classes. Their sum is even in each
coordinate, so its half is a lattice point.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 6.
-/

public section

open scoped IntegerVectorNotation

namespace IntegerVector

variable {m n : ℕ}

/-- The parity signature of an integral vector is its coordinatewise
reduction modulo `2`. -/
abbrev paritySignature
    (x : Fin n → ℤ) : Fin n → ZMod 2 :=
  fun k ↦ (x k : ZMod 2)

/-- Coordinatewise parity equality forces each coordinate sum
`x k + y k` to be even. -/
lemma even_add_of_sameParity
    (x y : Fin n → ℤ)
    (hparity : ∀ k : Fin n, (x k : ZMod 2) = (y k : ZMod 2)) :
    ∀ k : Fin n, Even (x k + y k) := by
  intro k
  -- Reduce evenness to a `ZMod 2` vanishing statement where subtraction and addition agree.
  rw [← ZMod.intCast_eq_zero_iff_even]
  calc
    ((x k + y k : ℤ) : ZMod 2) = ((x k : ZMod 2) + (y k : ZMod 2)) := by
      simp
    _ = ((x k : ZMod 2) - (y k : ZMod 2)) := by
      rw [sub_eq_add_neg]
      simp
    _ = ((x k - y k : ℤ) : ZMod 2) := by
      simp
    _ = 0 := by
      rw [Int.cast_sub, hparity k, sub_self]

/-- The coordinatewise integer half-sum of two vectors, using integer division by two.
For vectors of equal coordinatewise parity it gives their exact midpoint. -/
@[expose] def intHalfSum
    (x y : Fin n → ℤ) : Fin n → ℤ :=
  fun k ↦ (x k + y k) / 2

/-- The integral midpoint of two vectors with the same parity signature
has rational coordinates equal to the arithmetic midpoint of the endpoint casts. -/
lemma cast_intHalfSum_eq_average
    (x y : Fin n → ℤ)
    (hparity : ∀ k : Fin n, (x k : ZMod 2) = (y k : ZMod 2)) :
    ∀ k : Fin n,
      (intHalfSum x y k : ℚ) = (((x k : ℚ) + (y k : ℚ)) / 2) := by
  intro k
  -- First record that the midpoint numerator is divisible by `2`.
  have hsumEven : Even (x k + y k) := even_add_of_sameParity x y hparity k
  rw [even_iff_two_dvd] at hsumEven
  have htwoQ : ((2 : ℤ) : ℚ) ≠ 0 := by
    norm_num
  -- Then move integer division across the rational cast using that divisibility witness.
  calc
    (intHalfSum x y k : ℚ) = ((x k + y k : ℤ) : ℚ) / 2 := by
      exact Int.cast_div hsumEven htwoQ
    _ = (((x k : ℚ) + (y k : ℚ)) / 2) := by
      simp

/-- An injective row-indexed choice of parity signatures yields the
cardinality bound `m ≤ 2^n`. -/
lemma le_two_pow_of_injective_parity
    (σ : Fin m → (Fin n → ZMod 2))
    (hσinj : Function.Injective σ) :
    m ≤ 2 ^ n := by
  -- Compare the finite row type against the finite parity codomain by injectivity.
  calc
    m = Fintype.card (Fin m) := by simp
    _ ≤ Fintype.card (Fin n → ZMod 2) := Fintype.card_le_of_injective σ hσinj
    _ = 2 ^ n := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

end IntegerVector

variable {p : ℕ}

/-- Two embedded integer vectors with equal coordinatewise parity have a real affine midpoint
that also belongs to the embedded integer lattice. -/
lemma sameParity_midpoint_memIntegerLattice
    {z z' : Fin p → ℤ}
    (hparity : ∀ i : Fin p, (z i : ZMod 2) = (z' i : ZMod 2)) :
    midpoint ℝ (Int.cast ∘ z) (Int.cast ∘ z') ∈ (ℤ^p : Set (Fin p → ℝ)) := by
  -- Repackage the midpoint coordinates as integer half-sums.
  refine (mem_integerVectors_iff).2 ?_
  refine ⟨IntegerVector.intHalfSum z z', ?_⟩
  ext i
  have hsumEven := IntegerVector.even_add_of_sameParity z z' hparity i
  rw [even_iff_two_dvd] at hsumEven
  calc
    midpoint ℝ ((z i : ℝ)) ((z' i : ℝ)) = (((z i : ℝ) + (z' i : ℝ)) / 2) := by
      simp [midpoint, AffineMap.lineMap_apply_module]
      ring
    _ = ((((z i + z' i) / 2 : ℤ) : ℝ)) := by
      symm
      have htwo_ne : ((2 : ℤ) : ℝ) ≠ 0 := by norm_num
      simpa using (Int.cast_div hsumEven htwo_ne)

open scoped BigOperators

/-- Four pairwise distinct planar integer parity classes have an even coordinatewise sum, so
halving the sum yields a lattice point. -/
private lemma fourDistinctParities_halfSum_mem_integerVectors
    (u : Fin 4 → Fin 2 → ℤ)
    (hinj : Function.Injective (fun j : Fin 4 ↦ fun k : Fin 2 ↦ (u j k : ZMod 2))) :
    (fun k : Fin 2 ↦ ((u 0 k : ℝ) + (u 1 k : ℝ) + (u 2 k : ℝ) + (u 3 k : ℝ)) / 2) ∈
      ℤ^2 := by
  let parity : Fin 4 → Fin 2 → ZMod 2 :=
    fun j k ↦ (u j k : ZMod 2)
  have hcard : Fintype.card (Fin 4) = Fintype.card (Fin 2 → ZMod 2) := by
    simp [ZMod.card]
  have hbij : Function.Bijective parity :=
    (Fintype.bijective_iff_injective_and_card parity).2 ⟨hinj, hcard⟩
  let e : Fin 4 ≃ (Fin 2 → ZMod 2) := Equiv.ofBijective parity hbij
  have hsumParity : ∑ j : Fin 4, parity j = 0 := by
    calc
      ∑ j : Fin 4, parity j = ∑ q : Fin 2 → ZMod 2, q := e.sum_comp id
      _ = 0 := by decide
  have heven : ∀ k : Fin 2, Even (u 0 k + u 1 k + u 2 k + u 3 k) := by
    intro k
    rw [← ZMod.intCast_eq_zero_iff_even]
    have hk := congrFun hsumParity k
    simpa [parity, Fin.sum_univ_four] using hk
  refine mem_integerVectors_iff.mpr ⟨
    fun k ↦ (u 0 k + u 1 k + u 2 k + u 3 k) / 2, ?_⟩
  funext k
  have htwo_ne : ((2 : ℤ) : ℝ) ≠ 0 := by norm_num
  simpa [Int.cast_add] using (Int.cast_div (even_iff_two_dvd.mp (heven k)) htwo_ne).symm

/-- Four integral points whose
pairwise midpoints are nonintegral have an integral coordinatewise half-sum. -/
lemma fourIntegralPoints_halfSum_mem_integerVectors
    (x : Fin 4 → (Fin 2 → ℝ))
    (hx : ∀ i, x i ∈ ℤ^2)
    (hmid : ∀ i j, i ≠ j → midpoint ℝ (x i) (x j) ∉ ℤ^2) :
    (fun k : Fin 2 ↦ (x 0 k + x 1 k + x 2 k + x 3 k) / 2) ∈ ℤ^2 := by
  classical
  choose u hu using fun i ↦ mem_integerVectors_iff.mp (hx i)
  have hparity : Function.Injective
      (fun i : Fin 4 ↦ fun k : Fin 2 ↦ (u i k : ZMod 2)) := by
    intro i j hij
    by_contra hne
    have hmidInt := sameParity_midpoint_memIntegerLattice
      (z := u i) (z' := u j) (fun k ↦ congrFun hij k)
    apply hmid i j hne
    simpa [hu i, hu j] using hmidInt
  have hhalf := fourDistinctParities_halfSum_mem_integerVectors u hparity
  simpa [hu 0, hu 1, hu 2, hu 3] using hhalf
