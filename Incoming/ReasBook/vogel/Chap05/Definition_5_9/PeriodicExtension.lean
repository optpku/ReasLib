/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Periodic
public import Mathlib.Data.Matrix.Basic

/-!
# Periodic extension of finite rectangular arrays

An integer-indexed array is periodic in two coordinates when each coordinate
has the corresponding period. The extension reduces each index modulo its
side length and agrees with the original array on the base window.
-/

universe u

/- A two-dimensional integer-indexed array is `(n_x, n_y)`-periodic when each coordinate is
periodic with the corresponding period. -/
#check (@_root_.Matrix.IsPeriodic : ∀ {α : Type u}, ℕ → ℕ → (ℤ → ℤ → α) → Prop)

/- `Matrix.IsPeriodic n_x n_y t` means periodicity in each coordinate with the matching
side length. -/
#check (@_root_.Matrix.isPeriodic_iff :
  ∀ {α : Type u} {n_x n_y : ℕ} {t : ℤ → ℤ → α},
    Matrix.IsPeriodic n_x n_y t ↔
      (∀ j, Function.Periodic (fun i ↦ t i j) (n_x : ℤ)) ∧
        ∀ i, Function.Periodic (t i) (n_y : ℤ))

/- The first-coordinate periodicity extracted from `Matrix.IsPeriodic`. -/
#check (@_root_.Matrix.periodicX :
  ∀ {α : Type u} {n_x n_y : ℕ} {t : ℤ → ℤ → α},
    Matrix.IsPeriodic n_x n_y t →
      ∀ j, Function.Periodic (fun i ↦ t i j) (n_x : ℤ))

/- The second-coordinate periodicity extracted from `Matrix.IsPeriodic`. -/
#check (@_root_.Matrix.periodicY :
  ∀ {α : Type u} {n_x n_y : ℕ} {t : ℤ → ℤ → α},
    Matrix.IsPeriodic n_x n_y t →
      ∀ i, Function.Periodic (t i) (n_y : ℤ))

/- vogel | Chap05.Definition_5_9 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_9.PeriodicExtension
The periodic extension of a finite `n_x × n_y` array to integer indices. -/
#check (@_root_.Matrix.periodicExtension :
  ∀ {α : Type u} {n_x n_y : ℕ},
    0 < n_x → 0 < n_y → Matrix (Fin n_x) (Fin n_y) α → ℤ → ℤ → α)

/- The `[NeZero]` entry point for `Matrix.periodicExtension`, hiding the positivity witnesses. -/
#check (@_root_.Matrix.periodicExtensionOfNeZero :
  ∀ {α : Type u} {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y],
    Matrix (Fin n_x) (Fin n_y) α → ℤ → ℤ → α)

/- The defining reduced-index formula for `Matrix.periodicExtension`. -/
#check (@_root_.Matrix.periodicExtension_apply :
  ∀ {α : Type u} {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α) (i j : ℤ),
    Matrix.periodicExtension h_x h_y t i j =
      t (Fin.periodicIndex n_x h_x i) (Fin.periodicIndex n_y h_y j))

/- The periodic extension agrees with the original array on the base `Fin n_x × Fin n_y`
window. -/
#check (@_root_.Matrix.periodicExtension_apply_natCast :
  ∀ {α : Type u} {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α)
    (i : Fin n_x) (j : Fin n_y),
    Matrix.periodicExtension h_x h_y t ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = t i j)

/- The reduced-index formula for `Matrix.periodicExtensionOfNeZero`. -/
#check (@_root_.Matrix.periodicExtensionOfNeZero_apply :
  ∀ {α : Type u} {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) (i j : ℤ),
    Matrix.periodicExtensionOfNeZero t i j =
      t (Fin.periodicIndexOfNeZero i) (Fin.periodicIndexOfNeZero j))

/- The `[NeZero]` periodic extension agrees with the original array on the base window. -/
#check (@_root_.Matrix.periodicExtensionOfNeZero_apply_natCast :
  ∀ {α : Type u} {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α) (i : Fin n_x) (j : Fin n_y),
    Matrix.periodicExtensionOfNeZero t ((i : ℕ) : ℤ) ((j : ℕ) : ℤ) = t i j)

/- Adding one full period does not change the reduced `Fin` index. -/
#check (@_root_.Fin.periodicIndex_add_period :
  ∀ {n : ℕ} (h : 0 < n) (k : ℤ),
    Fin.periodicIndex n h (k + n) = Fin.periodicIndex n h k)

/- The periodic extension is periodic in both coordinate directions. -/
#check (@_root_.Matrix.periodicExtension_isPeriodic :
  ∀ {α : Type u} {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (t : Matrix (Fin n_x) (Fin n_y) α),
    Matrix.IsPeriodic n_x n_y (Matrix.periodicExtension h_x h_y t))

/- The `[NeZero]` periodic extension is periodic in both coordinate directions. -/
#check (@_root_.Matrix.periodicExtensionOfNeZero_isPeriodic :
  ∀ {α : Type u} {n_x n_y : ℕ} [NeZero n_x] [NeZero n_y]
    (t : Matrix (Fin n_x) (Fin n_y) α),
    Matrix.IsPeriodic n_x n_y (Matrix.periodicExtensionOfNeZero t))
