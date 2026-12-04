/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
-/

module

public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.LinearProgramming

/-! Chvátal closures of finite real matrix systems with designated integer coordinates. -/

open scoped Matrix

public section

variable {m n : ℕ}

/-- A Chvátal multiplier for a constraint matrix `A` and integer-coordinate set `I` is a
nonnegative row multiplier whose left product with `A` is integral on `I` and vanishes outside
`I`. -/
@[expose] def IsChvatalMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n))
    (u : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ u i) ∧
    IsMixedIntegerCoefficient I (u ᵥ* A)

/-- `IsChvatalMultiplier A I u` unfolds to nonnegativity, integrality on the integer variables,
and vanishing on the continuous variables. -/
theorem isChvatalMultiplier_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n))
    (u : Fin m → ℝ) :
    IsChvatalMultiplier A I u ↔
      (∀ i : Fin m, 0 ≤ u i) ∧
        (∀ j : Fin n, j ∈ I → ∃ z : ℤ, (u ᵥ* A) j = (z : ℝ)) ∧
          ∀ j : Fin n, j ∉ I → (u ᵥ* A) j = 0 :=
  Iff.rfl

/-- When all columns of `A` are designated integer, a Chvátal multiplier is a nonnegative
row multiplier whose left product with `A` has integral coordinates. -/
theorem isChvatalMultiplier_univ_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) :
    IsChvatalMultiplier A Finset.univ u ↔
      (∀ i : Fin m, 0 ≤ u i) ∧
        ∀ j : Fin n, ∃ z : ℤ, (u ᵥ* A) j = (z : ℝ) := by
  rw [isChvatalMultiplier_iff]
  constructor
  · rintro ⟨hu_nonneg, hu_int, _hu_zero⟩
    exact ⟨hu_nonneg, fun j ↦ hu_int j (Finset.mem_univ j)⟩
  · rintro ⟨hu_nonneg, hu_int⟩
    refine ⟨hu_nonneg, fun j _ ↦ hu_int j, fun j hj ↦ ?_⟩
    exact False.elim (hj (Finset.mem_univ j))

namespace IsChvatalMultiplier

/-- A Chvátal multiplier has nonnegative row coefficients. -/
theorem nonneg
    {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)}
    {u : Fin m → ℝ}
    (hu : IsChvatalMultiplier A I u)
    (i : Fin m) :
    0 ≤ u i :=
  hu.1 i

/-- The row-product coefficient vector of a Chvátal multiplier is mixed-integer on `I`. -/
theorem isMixedIntegerCoefficient
    {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)}
    {u : Fin m → ℝ}
    (hu : IsChvatalMultiplier A I u) :
    IsMixedIntegerCoefficient I (u ᵥ* A) :=
  hu.2

/-- The row-product coefficient vector of a Chvátal multiplier is integral on the
integer-variable coordinates. -/
theorem exists_int
    {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)}
    {u : Fin m → ℝ}
    (hu : IsChvatalMultiplier A I u)
    {j : Fin n}
    (hj : j ∈ I) :
    ∃ z : ℤ, (u ᵥ* A) j = (z : ℝ) :=
  hu.isMixedIntegerCoefficient.exists_int hj

/-- The row-product coefficient vector of a Chvátal multiplier vanishes on the continuous
coordinates. -/
theorem eq_zero_of_not_mem
    {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)}
    {u : Fin m → ℝ}
    (hu : IsChvatalMultiplier A I u)
    {j : Fin n}
    (hj : j ∉ I) :
    (u ᵥ* A) j = 0 :=
  hu.isMixedIntegerCoefficient.eq_zero_of_not_mem hj

end IsChvatalMultiplier

/-- The Chvátal closure of the feasible region `{x | A *ᵥ x ≤ b}` with integer coordinates `I`
consists of the feasible points satisfying every rounded inequality
`(u ᵥ* A) ⬝ᵥ x ≤ ⌊u ⬝ᵥ b⌋` from a nonnegative row multiplier `u` whose left product with `A`
is integral on `I` and zero on the continuous-variable coordinates. -/
@[expose] def chvatalClosure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    x ∈ primal_feasible_region A b ∧
      ∀ u : Fin m → ℝ,
        IsChvatalMultiplier A I u →
          (u ᵥ* A) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ)}

/-- Membership in `chvatalClosure A b I` means belonging to the original polyhedron and satisfying
every Chvátal inequality indexed by a Chvátal multiplier. -/
theorem chvatalClosure.mem_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ chvatalClosure A b I ↔
      x ∈ primal_feasible_region A b ∧
        ∀ u : Fin m → ℝ,
          IsChvatalMultiplier A I u →
            (u ᵥ* A) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ) :=
  Iff.rfl

/-- Membership in the Chvátal closure is equivalent to feasibility and satisfaction of every
rounded inequality whose row multiplier is nonnegative and whose induced coefficients are
integral on `I` and zero outside `I`. -/
theorem chvatalClosure.mem_expanded_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ chvatalClosure A b I ↔
      x ∈ primal_feasible_region A b ∧
        ∀ u : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ u i) →
          (∀ j : Fin n, j ∈ I → ∃ z : ℤ, (u ᵥ* A) j = (z : ℝ)) →
          (∀ j : Fin n, j ∉ I → (u ᵥ* A) j = 0) →
          (u ᵥ* A) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ) := by
  simp [chvatalClosure.mem_iff, isChvatalMultiplier_iff]

/-- The pure-integer Chvátal closure of a system with integer matrix `A` and right-hand side `b`
consists of the feasible real points satisfying every cut obtained by flooring the weighted
right-hand side, for nonnegative row multipliers with integral induced coefficients. -/
theorem mem_pure_integer_chvatalClosure_iff
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    (x : Fin n → ℝ) :
    x ∈ chvatalClosure (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ ↔
      x ∈ primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) ∧
        ∀ u : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ u i) →
          (∀ j : Fin n, ∃ z : ℤ, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ)) →
          (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x ≤
            ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
  simpa [Finset.mem_univ] using
    (chvatalClosure.mem_expanded_iff
      (A.map (Int.castRingHom ℝ))
      (fun i ↦ (b i : ℝ))
      Finset.univ
      x)

/-- The Chvátal closure is contained in the primal feasible region of `A *ᵥ x ≤ b`. -/
theorem chvatalClosure_subset_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    chvatalClosure A b I ⊆ primal_feasible_region A b := fun _ hx ↦ hx.1

end
