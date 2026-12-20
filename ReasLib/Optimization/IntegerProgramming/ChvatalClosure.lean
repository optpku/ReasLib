/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.MixedInteger
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.Constraints.ValidInequality
import ReasLib.Optimization.IntegerProgramming.IntegralPresentation
import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Choose
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Chvátal closures of finite real matrix systems with designated integer coordinates. -/

open scoped BigOperators Matrix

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

namespace ChvatalClosure

/-- The pure-integer Chvátal closure of `P` consists of the points of `P` satisfying
every rounded valid inequality with integer coefficients. -/
@[expose] def pureInteger (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    x ∈ P ∧
      ∀ c : Fin n → ℤ, ∀ d : ℝ,
        is_valid_inequality P (fun i ↦ (c i : ℝ)) d →
          (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ ((Int.floor d : ℤ) : ℝ)}

/-- Membership in `pureInteger P` means lying in `P` and satisfying every
rounded valid inequality with integer coefficients. -/
theorem mem_pureInteger_iff
    {P : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ pureInteger P ↔
      x ∈ P ∧
        ∀ c : Fin n → ℤ, ∀ d : ℝ,
          is_valid_inequality P (fun i ↦ (c i : ℝ)) d →
            (fun i ↦ (c i : ℝ)) ⬝ᵥ x ≤ ((Int.floor d : ℤ) : ℝ) :=
  Iff.rfl

/-- One pure-integer Chvátal closure step stays inside the ambient set. -/
lemma pureInteger_subset
    (P : Set (Fin n → ℝ)) :
    ChvatalClosure.pureInteger P ⊆ P := by
  intro x hx
  -- The closure predicate records ambient membership as its first field.
  exact (ChvatalClosure.mem_pureInteger_iff.mp hx).1

/-- Every iterate of the pure-integer Chvátal closure stays inside the initial set. -/
lemma iterate_pureInteger_subset
    (P : Set (Fin n → ℝ)) :
    ∀ s : ℕ, (ChvatalClosure.pureInteger^[s]) P ⊆ P
  | 0 => by
      intro x hx
      simpa using hx
  | s + 1 => by
      intro x hx
      -- First drop one closure step, then apply the induction hypothesis.
      rw [Function.iterate_succ_apply] at hx
      exact pureInteger_subset P
        (iterate_pureInteger_subset (ChvatalClosure.pureInteger P) s hx)

/-- Every iterate of the pure-integer Chvátal closure of `∅` is `∅`. -/
lemma iterate_pureInteger_empty
    (s : ℕ) :
    (ChvatalClosure.pureInteger^[s]) (∅ : Set (Fin n → ℝ)) = ∅ := by
  exact Set.eq_empty_of_subset_empty (iterate_pureInteger_subset ∅ s)

/-- Inclusion of sets implies inclusion of their pure-integer Chvátal closures. -/
theorem pureInteger_mono {P Q : Set (Fin n → ℝ)} (hPQ : P ⊆ Q) :
    pureInteger P ⊆ pureInteger Q := by
  intro x hx
  rw [mem_pureInteger_iff] at hx ⊢
  refine ⟨hPQ hx.1, ?_⟩
  intro c d hvalid
  exact hx.2 c d (is_valid_inequality_iff.mpr fun {_} hy ↦
    is_valid_inequality_iff.mp hvalid (hPQ hy))

/-- The pure-integer Chvátal closure of a finite real inequality system is its matrix
Chvátal closure with every column designated integer. -/
theorem pureInteger_eq_matrix
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    pureInteger (primal_feasible_region A b) = chvatalClosure A b Finset.univ := by
  ext x
  rw [mem_pureInteger_iff, chvatalClosure.mem_iff]
  constructor
  · rintro ⟨hx, hcuts⟩
    refine ⟨hx, ?_⟩
    intro u hu
    obtain ⟨hu_nonneg, hu_integral⟩ := (isChvatalMultiplier_univ_iff A u).mp hu
    choose c hc using hu_integral
    have hrow : u ᵥ* A = fun j ↦ (c j : ℝ) := funext hc
    have hvalid : is_valid_inequality (primal_feasible_region A b) (u ᵥ* A) (u ⬝ᵥ b) := by
      rw [is_valid_inequality_iff]
      intro y hy
      rw [← Matrix.dotProduct_mulVec]
      exact dotProduct_le_dotProduct_of_nonneg_left
        ((mem_primal_feasible_region_iff A b y).mp hy) hu_nonneg
    rw [hrow] at hvalid ⊢
    exact hcuts c (u ⬝ᵥ b) hvalid
  · rintro ⟨hx, hcuts⟩
    refine ⟨hx, ?_⟩
    intro c d hvalid
    have hnonempty : Set.Nonempty {y : Fin n → ℝ | A *ᵥ y ≤ b} :=
      ⟨x, (mem_primal_feasible_region_iff A b x).mp hx⟩
    obtain ⟨u, hu_nonneg, hrow, hub⟩ :=
      (is_valid_inequality.iff_exists_nonneg_row_multiplier A b
        (fun j ↦ (c j : ℝ)) d hnonempty).mp hvalid
    have hu : IsChvatalMultiplier A Finset.univ u :=
      (isChvatalMultiplier_univ_iff A u).mpr ⟨hu_nonneg, fun j ↦ ⟨c j, congrFun hrow j⟩⟩
    rw [← hrow]
    exact (hcuts u hu).trans (Int.cast_le.mpr (Int.floor_mono hub))

/-- Membership in the pure-integer Chvátal closure of a real inequality system is equivalent
to membership in its matrix closure with every column designated integer. -/
theorem mem_pureInteger_matrix_iff
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    x ∈ pureInteger (primal_feasible_region A b) ↔ x ∈ chvatalClosure A b Finset.univ := by
  rw [pureInteger_eq_matrix]

/-- The pure-integer Chvátal closure of a rational matrix polyhedron is the matrix closure of
the same system cast to the reals, with every column designated integer. -/
theorem pureInteger_eq_rationalMatrix
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    pureInteger (rational_matrix_polyhedron A b) =
      chvatalClosure (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ :=
  pureInteger_eq_matrix (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ))

/-- A point belongs to the pure-integer Chvátal closure of a rational matrix polyhedron
exactly when it belongs to the matrix closure of the same system cast to the reals. -/
theorem mem_pureInteger_rationalMatrix_iff
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (x : Fin n → ℝ) :
    x ∈ pureInteger (rational_matrix_polyhedron A b) ↔
      x ∈ chvatalClosure (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) Finset.univ := by
  rw [pureInteger_eq_rationalMatrix]

/-- For a multiplier `u` with coordinates in `[0, 1)`, an integral coordinate of the row
product with `A` lies between the sums of the negative and positive parts of that column. -/
lemma normalizedCutCoefficient_mem_Icc
    (A : Matrix (Fin m) (Fin n) ℤ)
    {u : Fin m → ℝ}
    (hu_nonneg : ∀ i : Fin m, 0 ≤ u i)
    (hu_lt_one : ∀ i : Fin m, u i < 1)
    {j : Fin n}
    {z : ℤ}
    (hz : (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ)) :
    z ∈ Set.Icc (∑ i : Fin m, min (A i j) 0) (∑ i : Fin m, max (A i j) 0) := by
  -- Bound each summand between the negative and positive parts of the corresponding matrix entry.
  have hlowerR :
      ((∑ i : Fin m, min (A i j) 0 : ℤ) : ℝ) ≤
        (u ᵥ* (A.map (Int.castRingHom ℝ))) j := by
    calc
      ((∑ i : Fin m, min (A i j) 0 : ℤ) : ℝ)
          = ∑ i : Fin m, ((min (A i j) 0 : ℤ) : ℝ) := by
              simp
      _ ≤ ∑ i : Fin m, u i * (A i j : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hij : 0 ≤ A i j
            · have hui : 0 ≤ u i := hu_nonneg i
              have hA_nonneg : 0 ≤ (A i j : ℝ) := by exact_mod_cast hij
              simpa [min_eq_right hij] using mul_nonneg hui hA_nonneg
            · have hA_nonpos : A i j ≤ 0 := le_of_lt (lt_of_not_ge hij)
              have hui : 0 ≤ u i := hu_nonneg i
              have hmul_nonpos : u i * (A i j : ℝ) ≤ 0 := by
                have hA_nonposR : (A i j : ℝ) ≤ 0 := by exact_mod_cast hA_nonpos
                exact mul_nonpos_of_nonneg_of_nonpos hui hA_nonposR
              have hmul_lower : (A i j : ℝ) ≤ u i * (A i j : ℝ) := by
                have hui_le_one : u i ≤ 1 := (hu_lt_one i).le
                have hA_nonposR : (A i j : ℝ) ≤ 0 := by exact_mod_cast hA_nonpos
                nlinarith
              simpa [min_eq_left hA_nonpos] using hmul_lower
      _ = (u ᵥ* (A.map (Int.castRingHom ℝ))) j := by
            simp [Matrix.vecMul, dotProduct]
  have hupperR :
      (u ᵥ* (A.map (Int.castRingHom ℝ))) j ≤
        ((∑ i : Fin m, max (A i j) 0 : ℤ) : ℝ) := by
    calc
      (u ᵥ* (A.map (Int.castRingHom ℝ))) j
          = ∑ i : Fin m, u i * (A i j : ℝ) := by
              simp [Matrix.vecMul, dotProduct]
      _ ≤ ∑ i : Fin m, ((max (A i j) 0 : ℤ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hij : 0 ≤ A i j
            · have hui : 0 ≤ u i := hu_nonneg i
              have hui_le_one : u i ≤ 1 := (hu_lt_one i).le
              have hmul : u i * (A i j : ℝ) ≤ (A i j : ℝ) := by
                have hA_nonneg : 0 ≤ (A i j : ℝ) := by exact_mod_cast hij
                nlinarith
              simpa [max_eq_left hij] using hmul
            · have hA_nonpos : A i j ≤ 0 := le_of_lt (lt_of_not_ge hij)
              have hui : 0 ≤ u i := hu_nonneg i
              have hmul_nonpos : u i * (A i j : ℝ) ≤ 0 := by
                have hA_nonposR : (A i j : ℝ) ≤ 0 := by exact_mod_cast hA_nonpos
                exact mul_nonpos_of_nonneg_of_nonpos hui hA_nonposR
              simpa [max_eq_right hA_nonpos] using hmul_nonpos
      _ = ((∑ i : Fin m, max (A i j) 0 : ℤ) : ℝ) := by simp
  constructor
  · rw [hz] at hlowerR
    exact_mod_cast hlowerR
  · rw [hz] at hupperR
    exact_mod_cast hupperR

/-- For a multiplier `u` with coordinates in `[0, 1)`, the rounded right-hand side lies
between the sums of the negative and positive parts of the integer right-hand side `b`. -/
lemma normalizedCutRhs_mem_Icc
    (b : Fin m → ℤ)
    {u : Fin m → ℝ}
    (hu_nonneg : ∀ i : Fin m, 0 ≤ u i)
    (hu_lt_one : ∀ i : Fin m, u i < 1) :
    Int.floor (u ⬝ᵥ fun i ↦ (b i : ℝ)) ∈
      Set.Icc (∑ i : Fin m, min (b i) 0) (∑ i : Fin m, max (b i) 0) := by
  -- The same coordinatewise bounds apply to the scalar dot product, then `floor` stays inside the
  -- enclosing integral interval.
  have hlowerR :
      ((∑ i : Fin m, min (b i) 0 : ℤ) : ℝ) ≤ u ⬝ᵥ (fun i ↦ (b i : ℝ)) := by
    calc
      ((∑ i : Fin m, min (b i) 0 : ℤ) : ℝ)
          = ∑ i : Fin m, ((min (b i) 0 : ℤ) : ℝ) := by
              simp
      _ ≤ ∑ i : Fin m, u i * (b i : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hbi : 0 ≤ b i
            · have hui : 0 ≤ u i := hu_nonneg i
              have hb_nonneg : 0 ≤ (b i : ℝ) := by exact_mod_cast hbi
              simpa [min_eq_right hbi] using mul_nonneg hui hb_nonneg
            · have hb_nonpos : b i ≤ 0 := le_of_lt (lt_of_not_ge hbi)
              have hui : 0 ≤ u i := hu_nonneg i
              have hmul_lower : (b i : ℝ) ≤ u i * (b i : ℝ) := by
                have hui_le_one : u i ≤ 1 := (hu_lt_one i).le
                have hb_nonposR : (b i : ℝ) ≤ 0 := by exact_mod_cast hb_nonpos
                nlinarith
              simpa [min_eq_left hb_nonpos] using hmul_lower
      _ = u ⬝ᵥ (fun i ↦ (b i : ℝ)) := by simp [dotProduct]
  have hupperR :
      u ⬝ᵥ (fun i ↦ (b i : ℝ)) ≤ ((∑ i : Fin m, max (b i) 0 : ℤ) : ℝ) := by
    calc
      u ⬝ᵥ (fun i ↦ (b i : ℝ)) = ∑ i : Fin m, u i * (b i : ℝ) := by simp [dotProduct]
      _ ≤ ∑ i : Fin m, ((max (b i) 0 : ℤ) : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            by_cases hbi : 0 ≤ b i
            · have hui : 0 ≤ u i := hu_nonneg i
              have hui_le_one : u i ≤ 1 := (hu_lt_one i).le
              have hmul : u i * (b i : ℝ) ≤ (b i : ℝ) := by
                have hb_nonneg : 0 ≤ (b i : ℝ) := by exact_mod_cast hbi
                nlinarith
              simpa [max_eq_left hbi] using hmul
            · have hb_nonpos : b i ≤ 0 := le_of_lt (lt_of_not_ge hbi)
              have hui : 0 ≤ u i := hu_nonneg i
              have hmul_nonpos : u i * (b i : ℝ) ≤ 0 := by
                have hb_nonposR : (b i : ℝ) ≤ 0 := by exact_mod_cast hb_nonpos
                exact mul_nonpos_of_nonneg_of_nonpos hui hb_nonposR
              simpa [max_eq_right hb_nonpos] using hmul_nonpos
      _ = ((∑ i : Fin m, max (b i) 0 : ℤ) : ℝ) := by simp
  constructor
  · exact Int.le_floor.mpr hlowerR
  · exact_mod_cast ((Int.floor_le _).trans hupperR)

/-- The normalized Chvátal cut pairs for an integer matrix `A` and right-hand side `b`
admit an exact finite enumeration. Each pair comes from a multiplier with coordinates in
`[0, 1)` and integral row product, and every such multiplier yields an enumerated pair. -/
lemma existsFiniteNormalizedCutPairs
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) :
    ∃ t : ℕ, ∃ cuts : Fin t → ((Fin n → ℤ) × ℤ),
      (∀ k : Fin t,
        ∃ u : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ u i) ∧
          (∀ i : Fin m, u i < 1) ∧
          (∀ j : Fin n, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = ((cuts k).1 j : ℝ)) ∧
          Int.floor (u ⬝ᵥ fun i ↦ (b i : ℝ)) = (cuts k).2) ∧
      ∀ u : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ u i) →
        (∀ i : Fin m, u i < 1) →
        (∀ j : Fin n, ∃ z : ℤ, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ)) →
        ∃ k : Fin t,
          (∀ j : Fin n, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = ((cuts k).1 j : ℝ)) ∧
          Int.floor (u ⬝ᵥ fun i ↦ (b i : ℝ)) = (cuts k).2 := by
  classical
  let coeffLower : Fin n → ℤ := fun j ↦ ∑ i : Fin m, min (A i j) 0
  let coeffUpper : Fin n → ℤ := fun j ↦ ∑ i : Fin m, max (A i j) 0
  let rhsLower : ℤ := ∑ i : Fin m, min (b i) 0
  let rhsUpper : ℤ := ∑ i : Fin m, max (b i) 0
  let coeffBox : Set (Fin n → ℤ) :=
    {c | ∀ j : Fin n, c j ∈ Set.Icc (coeffLower j) (coeffUpper j)}
  let cutPairs : Set ((Fin n → ℤ) × ℤ) :=
    {cd |
      ∃ u : Fin m → ℝ,
        (∀ i : Fin m, 0 ≤ u i) ∧
        (∀ i : Fin m, u i < 1) ∧
        (∀ j : Fin n, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (cd.1 j : ℝ)) ∧
        Int.floor (u ⬝ᵥ fun i ↦ (b i : ℝ)) = cd.2}
  have hcoeffBoxFinite : coeffBox.Finite := by
    -- Enumerate the bounded integral coefficient vectors coordinatewise.
    simpa [coeffBox, Set.pi] using
      (Set.Finite.pi' (t := fun j : Fin n ↦ Set.Icc (coeffLower j) (coeffUpper j))
        fun j ↦ Set.finite_Icc (coeffLower j) (coeffUpper j))
  have hcutPairsFinite : cutPairs.Finite := by
    have hsubset :
        cutPairs ⊆ coeffBox ×ˢ Set.Icc rhsLower rhsUpper := by
      intro cd hcd
      rcases hcd with ⟨u, hu_nonneg, hu_lt_one, hcoeff, hrhs⟩
      refine ⟨?_, ?_⟩
      · intro j
        exact normalizedCutCoefficient_mem_Icc A hu_nonneg hu_lt_one (hcoeff j)
      · simpa [rhsLower, rhsUpper, hrhs] using normalizedCutRhs_mem_Icc b hu_nonneg hu_lt_one
    exact (hcoeffBoxFinite.prod (Set.finite_Icc rhsLower rhsUpper)).subset hsubset
  obtain ⟨t, cuts, _hcuts_inj, hcuts_range⟩ := hcutPairsFinite.fin_param
  refine ⟨t, cuts, ?_, ?_⟩
  · -- Every enumerated pair comes from a normalized multiplier by construction.
    intro k
    have hk : cuts k ∈ cutPairs := by
      rw [← hcuts_range]
      exact ⟨k, rfl⟩
    exact hk
  · -- Every normalized multiplier contributes one of the enumerated cut pairs.
    intro u hu_nonneg hu_lt_one hu_int
    let cd : (Fin n → ℤ) × ℤ :=
      (fun j ↦ Classical.choose (hu_int j), Int.floor (u ⬝ᵥ fun i ↦ (b i : ℝ)))
    have hcd : cd ∈ cutPairs := by
      refine ⟨u, hu_nonneg, hu_lt_one, ?_, rfl⟩
      intro j
      exact Classical.choose_spec (hu_int j)
    rw [← hcuts_range] at hcd
    rcases hcd with ⟨k, hk⟩
    refine ⟨k, ?_, ?_⟩
    · intro j
      simpa [cd] using congrArg Prod.fst hk ▸ Classical.choose_spec (hu_int j)
    · simpa [cd] using (congrArg Prod.snd hk).symm

/-- For an integer matrix, the row product of the fractional parts of the multipliers equals
the original row product minus the integer row product of their floors. -/
lemma fract_vecMul_eq_sub_floor
    {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (u : Fin m → ℝ) :
    (fun i ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ)) =
      fun j ↦
        (u ᵥ* (A.map (Int.castRingHom ℝ))) j -
          (((fun i ↦ Int.floor (u i)) ᵥ* A) j : ℝ) := by
  funext j
  -- Expand the row product coordinatewise and split each coefficient into fractional and floor
  -- parts.
  calc
    ((fun i ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ))) j
        = ∑ i : Fin m, Int.fract (u i) * (A i j : ℝ) := by
            simp [Matrix.vecMul, dotProduct]
    _ = ∑ i : Fin m, (u i - Int.floor (u i)) * (A i j : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [← Int.self_sub_floor]
    _ = ∑ i : Fin m, (u i * (A i j : ℝ) - (Int.floor (u i) : ℝ) * (A i j : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
    _ = (∑ i : Fin m, u i * (A i j : ℝ)) - ∑ i : Fin m, (Int.floor (u i) : ℝ) * (A i j : ℝ) := by
          rw [Finset.sum_sub_distrib]
    _ = (u ᵥ* (A.map (Int.castRingHom ℝ))) j - (((fun i ↦ Int.floor (u i)) ᵥ* A) j : ℝ) := by
          simp [Matrix.vecMul, dotProduct]

/-- For an integer right-hand side, the dot product with the fractional parts of the multipliers
equals the original dot product minus the integer dot product with their floors. -/
lemma fract_dotProduct_eq_sub_floor
    {m : ℕ}
    (b : Fin m → ℤ)
    (u : Fin m → ℝ) :
    (fun i ↦ Int.fract (u i)) ⬝ᵥ (fun i ↦ (b i : ℝ)) =
      u ⬝ᵥ (fun i ↦ (b i : ℝ)) - (((fun i ↦ Int.floor (u i)) ⬝ᵥ b : ℤ) : ℝ) := by
  -- The scalar case is the same floor/fract decomposition used for row products.
  calc
    (fun i ↦ Int.fract (u i)) ⬝ᵥ (fun i ↦ (b i : ℝ))
        = ∑ i : Fin m, Int.fract (u i) * (b i : ℝ) := by
            simp [dotProduct]
    _ = ∑ i : Fin m, (u i - Int.floor (u i)) * (b i : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [← Int.self_sub_floor]
    _ = ∑ i : Fin m, (u i * (b i : ℝ) - (Int.floor (u i) : ℝ) * (b i : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
    _ = (∑ i : Fin m, u i * (b i : ℝ)) - ∑ i : Fin m, (Int.floor (u i) : ℝ) * (b i : ℝ) := by
          rw [Finset.sum_sub_distrib]
    _ = u ⬝ᵥ (fun i ↦ (b i : ℝ)) - (((fun i ↦ Int.floor (u i)) ⬝ᵥ b : ℤ) : ℝ) := by
          simp [dotProduct]

/-- If the row product of a real multiplier with an integer matrix `A` is integral, then
taking the fractional part of each multiplier coordinate preserves integrality of the row product. -/
lemma fractionalPartRowIntegral
    (A : Matrix (Fin m) (Fin n) ℤ)
    {u : Fin m → ℝ}
    (hu_int : ∀ j : Fin n, ∃ z : ℤ, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ)) :
    ∀ j : Fin n,
      ∃ z : ℤ,
        (((fun i : Fin m ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ))) j) = (z : ℝ) := by
  intro j
  rcases hu_int j with ⟨z, hz⟩
  refine ⟨z - ((fun i ↦ Int.floor (u i)) ᵥ* A) j, ?_⟩
  simp only [fract_vecMul_eq_sub_floor, hz]
  simp

/-- At a feasible point of the integral system `A x ≤ b`, the cut from the fractional
part of a nonnegative multiplier implies the rounded inequality from the original multiplier. -/
lemma multiplierCut_of_fractionalPartCut
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ)
    {x : Fin n → ℝ}
    (hx_poly :
      x ∈ primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)))
    {u : Fin m → ℝ}
    (hu_nonneg : ∀ i : Fin m, 0 ≤ u i)
    (hfract :
      (((fun i : Fin m ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x) ≤
        ((⌊(fun i : Fin m ↦ Int.fract (u i)) ⬝ᵥ (fun i ↦ (b i : ℝ))⌋ : ℤ) : ℝ)) :
    (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x ≤
      ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
  let uFrac : Fin m → ℝ := fun i ↦ Int.fract (u i)
  let uFloor : Fin m → ℤ := fun i ↦ Int.floor (u i)
  let uFloorR : Fin m → ℝ := fun i ↦ (uFloor i : ℝ)
  have huFloor_nonneg : ∀ i : Fin m, 0 ≤ uFloorR i := by
    intro i
    simpa [uFloorR, uFloor] using (show (0 : ℤ) ≤ Int.floor (u i) from
      Int.floor_nonneg.mpr (hu_nonneg i))
  have hx_rows : (A.map (Int.castRingHom ℝ)) *ᵥ x ≤ fun i ↦ (b i : ℝ) :=
    (mem_primal_feasible_region_iff _ _ _).mp hx_poly
  have hfloor_rhs :
      (uFloorR ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x ≤
        ((uFloor ⬝ᵥ b : ℤ) : ℝ) := by
    calc
      (uFloorR ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x
          = uFloorR ⬝ᵥ ((A.map (Int.castRingHom ℝ)) *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec]
      _ ≤ uFloorR ⬝ᵥ (fun i ↦ (b i : ℝ)) :=
            dotProduct_le_dotProduct_of_nonneg_left hx_rows huFloor_nonneg
      _ = ((uFloor ⬝ᵥ b : ℤ) : ℝ) := by
            simp [uFloorR, uFloor, dotProduct]
  have hu_eval :
      (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x =
        (((fun i : Fin m ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x) +
          ((uFloorR ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x) := by
    have hFloorRow :
        uFloorR ᵥ* (A.map (Int.castRingHom ℝ)) = fun j ↦ ((uFloor ᵥ* A) j : ℝ) := by
      funext j
      simp [uFloorR, Matrix.vecMul, dotProduct]
    have hFracRow :
        (fun i ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ)) =
          u ᵥ* (A.map (Int.castRingHom ℝ)) - (fun j ↦ ((uFloor ᵥ* A) j : ℝ)) :=
      fract_vecMul_eq_sub_floor A u
    rw [hFracRow, hFloorRow, sub_dotProduct, sub_add_cancel]
  have hu_rhs :
      u ⬝ᵥ (fun i ↦ (b i : ℝ)) =
        (uFrac ⬝ᵥ fun i ↦ (b i : ℝ)) + ((uFloor ⬝ᵥ b : ℤ) : ℝ) := by
    change u ⬝ᵥ (fun i ↦ (b i : ℝ)) =
      ((fun i ↦ Int.fract (u i)) ⬝ᵥ fun i ↦ (b i : ℝ)) + ((uFloor ⬝ᵥ b : ℤ) : ℝ)
    rw [fract_dotProduct_eq_sub_floor]
    exact (sub_add_cancel _ _).symm
  -- Rewrite both sides into the fractional and floor parts, then absorb the floor contribution
  -- with feasibility in the original system.
  calc
    (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x
        = (((fun i : Fin m ↦ Int.fract (u i)) ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x) +
            ((uFloorR ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x) := hu_eval
    _ ≤ ((⌊uFrac ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) + ((uFloor ⬝ᵥ b : ℤ) : ℝ) := by
          exact add_le_add hfract hfloor_rhs
    _ = ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
          calc
            (((⌊uFrac ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) + ((uFloor ⬝ᵥ b : ℤ) : ℝ))
                = (((⌊uFrac ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) + (uFloor ⬝ᵥ b) : ℤ) : ℝ) := by
                    simp
            _ = ((⌊(uFrac ⬝ᵥ fun i ↦ (b i : ℝ)) + (uFloor ⬝ᵥ b : ℤ)⌋ : ℤ) : ℝ) := by
                  rw [Int.floor_add_intCast]
            _ = ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
                  rw [hu_rhs]

/-- The pure-integer Chvátal closure of the real feasible region of a finite system
`A x ≤ b` with integer matrix `A` and integer right-hand side `b` is a rational polyhedron. -/
theorem isRationalPolyhedron_pureInteger
    (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) :
    is_rational_polyhedron
      (pureInteger
        (primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)))) := by
  classical
  obtain ⟨t, cuts, hcuts_source, hcuts_cover⟩ := existsFiniteNormalizedCutPairs A b
  let Arat : Matrix (Fin (m + t)) (Fin n) ℚ := Matrix.of fun r j ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => (A i j : ℚ)
    | Sum.inr k => ((cuts k).1 j : ℚ)
  let brat : Fin (m + t) → ℚ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => b i
    | Sum.inr k => (cuts k).2
  rw [is_rational_polyhedron_iff]
  refine ⟨m + t, Arat, brat, ?_⟩
  ext x
  constructor
  · intro hx
    rw [pureInteger_eq_matrix
      (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ))] at hx
    rw [mem_pure_integer_chvatalClosure_iff A b x] at hx
    rw [mem_rational_matrix_polyhedron]
    intro r
    rcases hsum : finSumFinEquiv.symm r with i | k
    · -- The first block reproduces the original system `A x ≤ b`.
      simpa [Arat, brat, hsum, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] using hx.1 i
    · -- The second block records the finitely many normalized Chvátal cuts.
      rcases hcuts_source k with ⟨u, hu_nonneg, _hu_lt_one, hcoeff, hrhs⟩
      have hu_int :
          ∀ j : Fin n, ∃ z : ℤ, (u ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ) := by
        intro j
        exact ⟨(cuts k).1 j, hcoeff j⟩
      have hcut :=
        hx.2 u hu_nonneg hu_int
      have hcutRow :
          (fun j ↦ ((cuts k).1 j : ℝ)) ⬝ᵥ x ≤ ((cuts k).2 : ℝ) := by
        calc
          (fun j ↦ ((cuts k).1 j : ℝ)) ⬝ᵥ x
              = (u ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x := by
                  congr 1
                  funext j
                  exact (hcoeff j).symm
          _ ≤ ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := hcut
          _ = ((cuts k).2 : ℝ) := by
                exact_mod_cast hrhs
      simpa [Arat, brat, hsum, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply] using hcutRow
  · intro hx
    rw [pureInteger_eq_matrix
      (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ))]
    rw [mem_pure_integer_chvatalClosure_iff A b x]
    have hxRows := (mem_rational_matrix_polyhedron Arat brat x).mp hx
    have hxPoly :
        x ∈ primal_feasible_region (A.map (Int.castRingHom ℝ)) (fun i ↦ (b i : ℝ)) := by
      rw [mem_primal_feasible_region_iff]
      intro i
      have hi := hxRows (Fin.castAdd t i)
      simpa [Arat, brat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, finSumFinEquiv_symm_apply_castAdd] using hi
    have hxCuts :
        ∀ k : Fin t,
          (fun j ↦ ((cuts k).1 j : ℝ)) ⬝ᵥ x ≤ ((cuts k).2 : ℝ) := by
      intro k
      have hk := hxRows (Fin.natAdd m k)
      simpa [Arat, brat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, finSumFinEquiv_symm_apply_natAdd] using hk
    refine ⟨hxPoly, ?_⟩
    intro u hu_nonneg hu_int
    let uFrac : Fin m → ℝ := fun i ↦ Int.fract (u i)
    have huFrac_nonneg : ∀ i : Fin m, 0 ≤ uFrac i := by
      intro i
      exact Int.fract_nonneg (u i)
    have huFrac_lt_one : ∀ i : Fin m, uFrac i < 1 := by
      intro i
      exact Int.fract_lt_one (u i)
    have huFrac_int :
        ∀ j : Fin n, ∃ z : ℤ, (uFrac ᵥ* (A.map (Int.castRingHom ℝ))) j = (z : ℝ) :=
      fractionalPartRowIntegral A hu_int
    obtain ⟨k, hk_coeff, hk_rhs⟩ :=
      hcuts_cover uFrac huFrac_nonneg huFrac_lt_one huFrac_int
    have hfract :
        (uFrac ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x ≤
          ((⌊uFrac ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
      have hcoeff_fun :
          uFrac ᵥ* (A.map (Int.castRingHom ℝ)) = fun j ↦ ((cuts k).1 j : ℝ) := by
        funext j
        exact hk_coeff j
      calc
        (uFrac ᵥ* (A.map (Int.castRingHom ℝ))) ⬝ᵥ x
            = (fun j ↦ ((cuts k).1 j : ℝ)) ⬝ᵥ x := by rw [hcoeff_fun]
        _ ≤ ((cuts k).2 : ℝ) := hxCuts k
        _ = ((⌊uFrac ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
              exact_mod_cast hk_rhs.symm
    exact multiplierCut_of_fractionalPartCut A b hxPoly hu_nonneg hfract

/-- Every iterate of the pure-integer Chvátal closure of a rational polyhedron is rational. -/
lemma isRationalPolyhedron_iterate_pureInteger
    (P : Set (Fin n → ℝ))
    (hP_rational : is_rational_polyhedron P) :
    ∀ s : ℕ, is_rational_polyhedron ((ChvatalClosure.pureInteger^[s]) P) := by
  intro s
  induction s with
  | zero =>
      simpa using hP_rational
  | succ s ih =>
      obtain ⟨m, A, b, hIterEq⟩ := is_rational_polyhedron_iff.mp ih
      obtain ⟨Aint, bint, hIntegralEq⟩ :=
        RationalMatrixPolyhedron.exists_int_system A b
      have hIterIntegral :
          (ChvatalClosure.pureInteger^[s]) P =
            primal_feasible_region (Aint.map (Int.castRingHom ℝ)) (fun i ↦ (bint i : ℝ)) := by
        rw [hIterEq]
        exact hIntegralEq
      -- The integral presentation lets us apply rationality of a single closure step.
      rw [Function.iterate_succ_apply']
      rw [hIterIntegral]
      exact ChvatalClosure.isRationalPolyhedron_pureInteger Aint bint

end ChvatalClosure

/-- The Chvátal closure is contained in the primal feasible region of `A *ᵥ x ≤ b`. -/
theorem chvatalClosure_subset_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    chvatalClosure A b I ⊆ primal_feasible_region A b := fun _ hx ↦ hx.1


/-- A restricted Chvátal multiplier is an admissible multiplier from the mixed-integer Chvátal
system with the additional pointwise strict bound `u_i < 1`. -/
@[expose] def IsRestrictedChvatalMultiplier
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n))
    (u : Fin m → ℝ) : Prop :=
  IsChvatalMultiplier A I u ∧ ∀ i : Fin m, u i < 1

namespace IsRestrictedChvatalMultiplier

/-- A restricted Chvátal multiplier is in particular a Chvátal multiplier. -/
theorem isChvatalMultiplier
    {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)}
    {u : Fin m → ℝ}
    (hu : IsRestrictedChvatalMultiplier A I u) :
    IsChvatalMultiplier A I u :=
  hu.1

/-- Every coordinate of a restricted Chvátal multiplier is strictly less than `1`. -/
theorem lt_one
    {A : Matrix (Fin m) (Fin n) ℝ}
    {I : Finset (Fin n)}
    {u : Fin m → ℝ}
    (hu : IsRestrictedChvatalMultiplier A I u) (i : Fin m) :
    u i < 1 :=
  hu.2 i

end IsRestrictedChvatalMultiplier

/-- `IsRestrictedChvatalMultiplier A I u` means that `u` is a Chvátal multiplier and each
coordinate also satisfies the strict bound `u_i < 1`. -/
theorem isRestrictedChvatalMultiplier_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n))
    (u : Fin m → ℝ) :
    IsRestrictedChvatalMultiplier A I u ↔
      IsChvatalMultiplier A I u ∧
        ∀ i : Fin m, u i < 1 :=
  Iff.rfl

/-- Expanded companion form of `IsRestrictedChvatalMultiplier`, exposing the underlying
Chvátal-multiplier conditions together with the extra strict bound. -/
theorem isRestrictedChvatalMultiplier_expanded_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Finset (Fin n))
    (u : Fin m → ℝ) :
    IsRestrictedChvatalMultiplier A I u ↔
      (∀ i : Fin m, 0 ≤ u i) ∧
        (∀ i : Fin m, u i < 1) ∧
          (∀ j : Fin n, j ∈ I → ∃ z : ℤ, (u ᵥ* A) j = (z : ℝ)) ∧
            ∀ j : Fin n, j ∉ I → (u ᵥ* A) j = 0 := by
  constructor
  · rintro ⟨hu, hu_lt_one⟩
    rcases (isChvatalMultiplier_iff A I u).1 hu with ⟨hu_nonneg, hu_int, hu_zero⟩
    exact ⟨hu_nonneg, hu_lt_one, hu_int, hu_zero⟩
  · rintro ⟨hu_nonneg, hu_lt_one, hu_int, hu_zero⟩
    exact ⟨(isChvatalMultiplier_iff A I u).2 ⟨hu_nonneg, hu_int, hu_zero⟩, hu_lt_one⟩

/-- The intersection of `P = {x : ℝ^n | A x ≤ b}` with all restricted Chvátal inequalities
defined by admissible multipliers `u` satisfying `u_i < 1` for every row index `i`. -/
@[expose] def restrictedChvatalIntersection
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    x ∈ primal_feasible_region A b ∧
      ∀ u : Fin m → ℝ,
        IsRestrictedChvatalMultiplier A I u →
          (u ᵥ* A) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ)}

/-- Membership in `restrictedChvatalIntersection A b I` means belonging to the original
polyhedron and satisfying every restricted Chvátal inequality. -/
theorem restrictedChvatalIntersection.mem_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ restrictedChvatalIntersection A b I ↔
      x ∈ primal_feasible_region A b ∧
        ∀ u : Fin m → ℝ,
          IsRestrictedChvatalMultiplier A I u →
            (u ᵥ* A) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ) :=
  Iff.rfl

/-- Expanded companion form of `restrictedChvatalIntersection.mem_iff`, exposing the
underlying Chvátal-multiplier conditions together with the extra bound `u_i < 1`. -/
theorem restrictedChvatalIntersection.mem_expanded_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ restrictedChvatalIntersection A b I ↔
      x ∈ primal_feasible_region A b ∧
        ∀ u : Fin m → ℝ,
          (∀ i : Fin m, 0 ≤ u i) →
          (∀ i : Fin m, u i < 1) →
          (∀ j : Fin n, j ∈ I → ∃ z : ℤ, (u ᵥ* A) j = (z : ℝ)) →
          (∀ j : Fin n, j ∉ I → (u ᵥ* A) j = 0) →
          (u ᵥ* A) ⬝ᵥ x ≤ ((⌊u ⬝ᵥ b⌋ : ℤ) : ℝ) := by
  simp [restrictedChvatalIntersection, isRestrictedChvatalMultiplier_expanded_iff]

/-- The mixed-integer Chvátal closure is contained in the intersection obtained by restricting
to multipliers with `u_i < 1`, since every restricted multiplier is still admissible. -/
theorem chvatalClosure.subset_restrictedIntersection
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    chvatalClosure A b I ⊆ restrictedChvatalIntersection A b I := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  intro u hu
  exact hx.2 u hu.isChvatalMultiplier

/-- The restricted Chvátal intersection is contained in the original polyhedron. -/
theorem restrictedChvatalIntersection.subset_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    restrictedChvatalIntersection A b I ⊆ primal_feasible_region A b := fun _ hx ↦ hx.1

/-- On a rational system `A x ≤ b`, the real restricted Chvátal intersection is exactly the
original rational polyhedron together with all restricted Chvátal inequalities. -/
theorem restrictedChvatalIntersection.mem_rat_iff
    (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ)
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ restrictedChvatalIntersection (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) I ↔
      x ∈ rational_matrix_polyhedron A b ∧
        ∀ u : Fin m → ℝ,
          IsRestrictedChvatalMultiplier (A.map (Rat.castHom ℝ)) I u →
            (u ᵥ* (A.map (Rat.castHom ℝ))) ⬝ᵥ x ≤
              ((⌊u ⬝ᵥ fun i ↦ (b i : ℝ)⌋ : ℤ) : ℝ) := by
  simp [restrictedChvatalIntersection, rational_matrix_polyhedron]

/-- For the `1 × 1` matrix `[1]`, the row product `(u ᵥ* A) 0`
reduces to the unique multiplier coordinate `u 0`. -/
private lemma vecMul_oneByOneOne_apply
    (u : Fin 1 → ℝ) :
    (u ᵥ* !![(1 : ℝ)]) 0 = u 0 := by
  -- Normalize the unique summand in the `1 × 1` row product.
  simp [Matrix.vecMul, dotProduct]

/-- Every restricted multiplier for the one-row system `x ≤ 1 / 2`
must vanish, because its unique coordinate is an integer in the interval `[0, 1)`. -/
private lemma restrictedMultiplier_oneByOne_eq_zero
    (u : Fin 1 → ℝ)
    (hu : IsRestrictedChvatalMultiplier !![(1 : ℝ)] Finset.univ u) :
    u 0 = 0 := by
  have hzero_mem : (0 : Fin 1) ∈ (Finset.univ : Finset (Fin 1)) := by
    simp
  rcases
      (isRestrictedChvatalMultiplier_expanded_iff !![(1 : ℝ)] Finset.univ u).1 hu with
    ⟨hu_nonneg, hu_lt_one, hu_int, _⟩
  rcases hu_int 0 hzero_mem with ⟨z, hz⟩
  have hu0_eq_z : u 0 = (z : ℝ) := by
    simpa [vecMul_oneByOneOne_apply] using hz
  -- Convert the real inequalities on `u 0` into integer bounds on `z`.
  have hz_nonneg : 0 ≤ z := by
    have h : 0 ≤ (z : ℝ) := by
      simpa [hu0_eq_z] using hu_nonneg 0
    exact_mod_cast h
  have hz_lt_one : z < 1 := by
    have h : (z : ℝ) < 1 := by
      simpa [hu0_eq_z] using hu_lt_one 0
    exact_mod_cast h
  -- An integer lying in `[0, 1)` can only be `0`.
  have hz_zero : z = 0 := by
    omega
  calc
    u 0 = (u ᵥ* !![(1 : ℝ)]) 0 := by
      symm
      exact vecMul_oneByOneOne_apply u
    _ = (z : ℝ) := hz
    _ = 0 := by
      simp [hz_zero]

/-- The witness `x = 1 / 2` belongs to the restricted Chvátal
intersection for the one-row system `x ≤ 1 / 2`, because every restricted multiplier is zero. -/
private lemma half_mem_restrictedChvatalIntersection :
    (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ)) ∈
      restrictedChvatalIntersection
        !![(1 : ℝ)]
        (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ))
        Finset.univ := by
  rw [restrictedChvatalIntersection.mem_iff]
  constructor
  · -- First verify that the witness lies in the original polyhedron `x ≤ 1 / 2`.
    rw [mem_primal_feasible_region_iff]
    intro i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct]
  · intro u hu
    -- Every restricted multiplier collapses to the zero multiplier in this example.
    have hu_zero : u 0 = 0 := restrictedMultiplier_oneByOne_eq_zero u hu
    simp [Matrix.vecMul, dotProduct, hu_zero]

/-- The unrestricted multiplier `u = 1` yields the cut `x ≤ 0`, so
the witness `x = 1 / 2` is not in the full Chvátal closure of the same one-row system. -/
private lemma half_not_mem_chvatalClosure :
    (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ)) ∉
      chvatalClosure
        !![(1 : ℝ)]
        (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ))
        Finset.univ := by
  intro hx
  rw [chvatalClosure.mem_iff] at hx
  -- The constant multiplier `u = 1` is admissible for the unrestricted closure.
  have hu_one : IsChvatalMultiplier !![(1 : ℝ)] Finset.univ (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    rw [isChvatalMultiplier_iff]
    constructor
    · intro i
      fin_cases i
      norm_num
    constructor
    · intro j hj
      refine ⟨1, ?_⟩
      fin_cases j
      simp [Matrix.vecMul, dotProduct]
    · intro j hj
      fin_cases j
      simp at hj
  have hcut := hx.2 (fun _ : Fin 1 ↦ (1 : ℝ)) hu_one
  -- The resulting Chvátal inequality simplifies to the contradiction `1 / 2 ≤ 0`.
  norm_num [Matrix.vecMul, dotProduct] at hcut

/-- There exists a rational polyhedron
`P = {x : ℝ^n | A x ≤ b}` and a mixed-integer set `S = P ∩ (ℤ^I × ℝ^C)` for which the Chvátal
closure `P^Ch` is not the intersection of `P` with all restricted Chvátal inequalities, where
"restricted" means that the Chvátal multipliers satisfy `u_i < 1` for every row index `i`. -/
theorem chvatalClosure.exists_ne_restrictedIntersection :
    ∃ m n : ℕ,
      ∃ A : Matrix (Fin m) (Fin n) ℚ,
      ∃ b : Fin m → ℚ,
      ∃ I : Finset (Fin n),
        chvatalClosure (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) I ≠
          restrictedChvatalIntersection (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) I := by
  -- Use the one-dimensional rational system `x ≤ 1 / 2` as the counterexample.
  let A : Matrix (Fin 1) (Fin 1) ℚ := !![(1 : ℚ)]
  let b : Fin 1 → ℚ := fun _ ↦ (1 : ℚ) / 2
  have hA :
      A.map (Rat.castHom ℝ) = !![(1 : ℝ)] := by
    -- The chosen rational matrix becomes the real `1 × 1` matrix `[1]` after coercion.
    ext i j
    fin_cases i
    fin_cases j
    simp [A, Matrix.map_apply]
  have hb :
      (fun i ↦ (b i : ℝ)) = (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ)) := by
    -- The right-hand side is the constant vector with unique entry `1 / 2`.
    funext i
    fin_cases i
    simp [b]
  refine ⟨1, 1, A, b, Finset.univ, ?_⟩
  have hwitness_mem_restricted :
      (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ)) ∈
        restrictedChvatalIntersection
          (A.map (Rat.castHom ℝ))
          (fun i ↦ (b i : ℝ))
          Finset.univ := by
    -- The witness survives every restricted cut because the restricted multipliers are zero.
    rw [hA, hb]
    exact half_mem_restrictedChvatalIntersection
  have hwitness_not_mem_closure :
      (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ)) ∉
        chvatalClosure
          (A.map (Rat.castHom ℝ))
          (fun i ↦ (b i : ℝ))
          Finset.univ := by
    -- The unrestricted multiplier `u = 1` cuts off the same witness from the closure.
    rw [hA, hb]
    exact half_not_mem_chvatalClosure
  intro hEq
  have hwitness_mem_closure :
      (fun _ : Fin 1 ↦ ((1 : ℚ) / 2 : ℝ)) ∈
        chvatalClosure
          (A.map (Rat.castHom ℝ))
          (fun i ↦ (b i : ℝ))
          Finset.univ := by
    -- Equality of the two sets would force the witness into the Chvátal closure.
    rw [hEq]
    exact hwitness_mem_restricted
  exact hwitness_not_mem_closure hwitness_mem_closure

end
