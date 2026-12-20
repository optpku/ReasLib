/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ReasLib.Optimization.MixedInteger

/-! Mixing sets in head-tail coordinates and their fractional-part data. -/

public section

variable {n : ℕ}

/-- The mixing set associated with rational data
`b₁, …, bₙ` is the mixed-integer subset of `ℝ^(n+1)` consisting of vectors
`(x₀, …, xₙ)` with `x₀ ≥ 0`, tail in `integerVectors n`, and
`x₀ + x_t ≥ b_t` for `t = 1, …, n`. -/
@[expose] def mixingSet (b : Fin n → ℚ) : Set (Fin (n + 1) → ℝ) :=
  {x |
    0 ≤ x 0 ∧
      (fun t : Fin n ↦ x t.succ) ∈ integerVectors n ∧
      ∀ t : Fin n, (b t : ℝ) ≤ x 0 + x t.succ}

/-- Membership in `mixingSet b` is exactly nonnegativity of the zeroth coordinate, integrality of
the tail vector, and the mixing inequalities. -/
theorem mem_mixingSet_iff {b : Fin n → ℚ} {x : Fin (n + 1) → ℝ} :
    x ∈ mixingSet b ↔
      0 ≤ x 0 ∧
        (fun t : Fin n ↦ x t.succ) ∈ integerVectors n ∧
        ∀ t : Fin n, (b t : ℝ) ≤ x 0 + x t.succ := by
  rfl

/-- A vector belongs to `mixingSet b` exactly when its zeroth coordinate is nonnegative, each
successor coordinate is an integer cast to ℝ, and all mixing inequalities hold. -/
theorem mem_mixingSet_iff_forall {b : Fin n → ℚ} {x : Fin (n + 1) → ℝ} :
    x ∈ mixingSet b ↔
      0 ≤ x 0 ∧
        (∀ t : Fin n, x t.succ ∈ Set.range (fun z : ℤ ↦ (z : ℝ))) ∧
        ∀ t : Fin n, (b t : ℝ) ≤ x 0 + x t.succ := by
  rw [mem_mixingSet_iff, mem_integerVectors_iff_forall]

/-- The fractional part data `f_t = b_t - ⌊b_t⌋` attached to the
mixing set. -/
@[expose] noncomputable def mixingFractionalPart (b : Fin n → ℚ) (t : Fin n) : ℝ :=
  Int.fract (b t : ℝ)

/-- The `t`-th mixing fractional part is `Int.fract (b t)`. -/
@[simp] theorem mixingFractionalPart_eq_fract (b : Fin n → ℚ) (t : Fin n) :
    mixingFractionalPart b t = Int.fract (b t : ℝ) := rfl

/-- The extended fractional-part vector has `f₀ = 0` and
`f_t = b_t - ⌊b_t⌋` for `t = 1, …, n`. -/
@[expose] noncomputable def extendedMixingFractionalPart (b : Fin n → ℚ) : Fin (n + 1) → ℝ :=
  Fin.cases 0 (mixingFractionalPart b)

/-- The zeroth coordinate of the extended fractional-part vector is `0`. -/
@[simp] theorem extendedMixingFractionalPart_zero (b : Fin n → ℚ) :
    extendedMixingFractionalPart b 0 = 0 := rfl

/-- The successor coordinates of the extended fractional-part vector recover the original
fractional parts. -/
@[simp] theorem extendedMixingFractionalPart_succ (b : Fin n → ℚ) (t : Fin n) :
    extendedMixingFractionalPart b t.succ = mixingFractionalPart b t := rfl

/-- The convex hull `P^mix` of the mixing set. -/
@[expose] def mixingHull (b : Fin n → ℚ) : Set (Fin (n + 1) → ℝ) :=
  convexHull ℝ (mixingSet b)

/-- The coordinate vector with zeroth entry `0` and
successor entries given by ceilings of `b` belongs to the mixing set. -/
lemma ceiling_witness_mem_mixingSet (b : Fin n → ℚ) :
    (fun i : Fin (n + 1) ↦ Fin.cases 0 (fun t : Fin n ↦ (⌈b t⌉ : ℝ)) i) ∈ mixingSet b := by
  rw [mem_mixingSet_iff]
  refine ⟨by simp, ?_, ?_⟩
  · rw [mem_integerVectors_iff_forall]
    intro t
    exact ⟨⌈b t⌉, by simp⟩
  · intro t
    have hceil : ((b t : ℚ) : ℝ) ≤ (⌈b t⌉ : ℝ) := by
      exact_mod_cast Int.le_ceil (b t)
    simpa using hceil

/-- The mixing set is nonempty for every rational right-hand side. -/
theorem mixingSet_nonempty (b : Fin n → ℚ) :
    (mixingSet b).Nonempty := by
  exact ⟨fun i : Fin (n + 1) ↦ Fin.cases 0 (fun t : Fin n ↦ (⌈b t⌉ : ℝ)) i,
    ceiling_witness_mem_mixingSet b⟩
