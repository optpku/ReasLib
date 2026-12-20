/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import ReasLib.Algebra.Ring.Periodic
public import ReasLib.Data.Fin.Periodic

/-!
# Periodic extensions of finite matrices

`Matrix.IsPeriodic` describes an integer-indexed array with separate periods in
its two coordinates. It is equivalent to invariance under replacing either
index by a congruent integer modulo its period. For a matrix with positive side
lengths, `Matrix.periodicExtension` reduces both indices modulo their side
lengths, giving a periodic array that agrees with the original matrix on its
finite index ranges.
-/

public section

open scoped Matrix

universe u

namespace Matrix

variable {α : Type u}

/-- A two-dimensional integer-indexed array is `(n_x, n_y)`-periodic when each coordinate is
periodic with the corresponding period. -/
@[expose] def IsPeriodic (n_x n_y : ℕ) (t : ℤ → ℤ → α) : Prop :=
  (∀ j, Function.Periodic (fun i ↦ t i j) (n_x : ℤ)) ∧
    ∀ i, Function.Periodic (t i) (n_y : ℤ)

/-- `Matrix.IsPeriodic n_x n_y t` means periodicity in each coordinate with the matching
side length. -/
theorem isPeriodic_iff {n_x n_y : ℕ} {t : ℤ → ℤ → α} :
    IsPeriodic n_x n_y t ↔
      (∀ j, Function.Periodic (fun i ↦ t i j) (n_x : ℤ)) ∧
        ∀ i, Function.Periodic (t i) (n_y : ℤ) := by
  rfl

/-- A two-dimensional array is `(n_x, n_y)`-periodic exactly when
equality holds along each coordinate whenever the corresponding integer indices are congruent
modulo the matching side length. -/
theorem isPeriodic_iff_modEq {n_x n_y : ℕ} {t : ℤ → ℤ → α} :
    IsPeriodic n_x n_y t ↔
      (∀ i i' j, i ≡ i' [ZMOD n_x] → t i j = t i' j) ∧
        ∀ i j j', j ≡ j' [ZMOD n_y] → t i j = t i j' := by
  constructor
  · intro h
    rcases isPeriodic_iff.mp h with ⟨h_x, h_y⟩
    refine ⟨?_, ?_⟩
    · intro i i' j hij
      exact Function.Periodic.eq_of_int_modEq (h_x j) hij
    · intro i j j' hij
      exact Function.Periodic.eq_of_int_modEq (h_y i) hij
  · rintro ⟨h_x, h_y⟩
    exact isPeriodic_iff.mpr
      ⟨fun j ↦ Function.periodic_of_int_modEq (fun i i' hij ↦ h_x i i' j hij),
        fun i ↦ Function.periodic_of_int_modEq (fun j j' hij ↦ h_y i j j' hij)⟩

/-- The first-coordinate periodicity extracted from `Matrix.IsPeriodic`. -/
theorem periodicX {n_x n_y : ℕ} {t : ℤ → ℤ → α} (h : IsPeriodic n_x n_y t) :
    ∀ j, Function.Periodic (fun i ↦ t i j) (n_x : ℤ) :=
  isPeriodic_iff.mp h |>.1

/-- The second-coordinate periodicity extracted from `Matrix.IsPeriodic`. -/
theorem periodicY {n_x n_y : ℕ} {t : ℤ → ℤ → α} (h : IsPeriodic n_x n_y t) :
    ∀ i, Function.Periodic (t i) (n_y : ℤ) :=
  isPeriodic_iff.mp h |>.2

/-- The periodic extension of a finite `n_x × n_y` array to integer indices. -/
@[expose] def periodicExtension {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α) :
    ℤ → ℤ → α :=
  fun i j ↦ t (Fin.periodicIndex n_x h_x i) (Fin.periodicIndex n_y h_y j)

/-- The `[NeZero]` entry point for `Matrix.periodicExtension`, hiding the positivity witnesses. -/
abbrev periodicExtensionOfNeZero {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) : ℤ → ℤ → α :=
  periodicExtension n_x.pos_of_neZero n_y.pos_of_neZero t

/-- The defining reduced-index formula for `Matrix.periodicExtension`. -/
theorem periodicExtension_apply {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α)
    (i j : ℤ) :
    periodicExtension h_x h_y t i j =
      t (Fin.periodicIndex n_x h_x i) (Fin.periodicIndex n_y h_y j) := by
  simp [periodicExtension]

/-- The periodic extension agrees with the original array on the base `Fin n_x × Fin n_y`
window. -/
theorem periodicExtension_apply_natCast {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α)
    (i : Fin n_x) (j : Fin n_y) :
    periodicExtension h_x h_y t ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = t i j := by
  simp [periodicExtension, Fin.periodicIndex_natCast h_x i,
    Fin.periodicIndex_natCast h_y j]

/-- The reduced-index formula for `Matrix.periodicExtensionOfNeZero`. -/
theorem periodicExtensionOfNeZero_apply {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) (i j : ℤ) :
    periodicExtensionOfNeZero t i j =
      t (Fin.periodicIndexOfNeZero i) (Fin.periodicIndexOfNeZero j) := by
  simpa [periodicExtensionOfNeZero, Fin.periodicIndexOfNeZero] using
    periodicExtension_apply n_x.pos_of_neZero n_y.pos_of_neZero t i j

/-- The `[NeZero]` periodic extension agrees with the original array on the base window. -/
theorem periodicExtensionOfNeZero_apply_natCast {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) (i : Fin n_x) (j : Fin n_y) :
    periodicExtensionOfNeZero t ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = t i j := by
  simpa [periodicExtensionOfNeZero] using
    periodicExtension_apply_natCast n_x.pos_of_neZero n_y.pos_of_neZero t i j

/-- The periodic extension is periodic in both coordinate directions. -/
theorem periodicExtension_isPeriodic {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α) :
    IsPeriodic n_x n_y (periodicExtension h_x h_y t) := by
  -- Reduce two-dimensional periodicity to the independent periodicity of each coordinate.
  refine isPeriodic_iff.mpr ⟨?_, ?_⟩
  · intro j i
    -- Adding one horizontal period leaves the reduced `Fin n_x` index unchanged.
    simp [periodicExtension, Fin.periodicIndex_add_period h_x i]
  · intro i j
    -- Adding one vertical period leaves the reduced `Fin n_y` index unchanged.
    simp [periodicExtension, Fin.periodicIndex_add_period h_y j]

/-- The `[NeZero]` periodic extension is periodic in both coordinate directions. -/
theorem periodicExtensionOfNeZero_isPeriodic {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) :
    IsPeriodic n_x n_y (periodicExtensionOfNeZero t) := by
  simpa [periodicExtensionOfNeZero] using
    periodicExtension_isPeriodic n_x.pos_of_neZero n_y.pos_of_neZero t

/-- The periodic extension of a finite `n_x × n_y` array is
`(n_x, n_y)`-periodic and agrees with the original array on the base `Fin n_x × Fin n_y`
window. -/
theorem periodicExtension_spec {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α) :
    IsPeriodic n_x n_y (periodicExtension h_x h_y t) ∧
      ∀ i : Fin n_x, ∀ j : Fin n_y,
        periodicExtension h_x h_y t ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = t i j := by
  exact ⟨periodicExtension_isPeriodic h_x h_y t, periodicExtension_apply_natCast h_x h_y t⟩

/-- The `[NeZero]` periodic extension of a finite `n_x × n_y` array is `(n_x, n_y)`-periodic
and agrees with the original array on the base `Fin n_x × Fin n_y` window. -/
theorem periodicExtensionOfNeZero_spec {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) :
    IsPeriodic n_x n_y (periodicExtensionOfNeZero t) ∧
      ∀ i : Fin n_x, ∀ j : Fin n_y,
        periodicExtensionOfNeZero t ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = t i j := by
  exact ⟨periodicExtensionOfNeZero_isPeriodic t, periodicExtensionOfNeZero_apply_natCast t⟩

end Matrix
