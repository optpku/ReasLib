module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Real.Basic

public section

namespace Fin

/-- Concatenation of two finite blocks of real coordinates as a linear equivalence. -/
@[expose] def appendLinearEquiv (n p : ℕ) :
    ((Fin n → ℝ) × (Fin p → ℝ)) ≃ₗ[ℝ] (Fin (n + p) → ℝ) where
  toEquiv := Fin.appendEquiv n p
  map_add' x y := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.appendEquiv]
    · intro j
      simp [Fin.appendEquiv]
  map_smul' a x := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [Fin.appendEquiv]
    · intro j
      simp [Fin.appendEquiv]

/-- The linear equivalence acts on coordinate pairs by ordinary concatenation. -/
theorem appendLinearEquiv_apply {n p : ℕ} (x : (Fin n → ℝ) × (Fin p → ℝ)) :
    appendLinearEquiv n p x = Fin.appendEquiv n p x :=
  rfl

/-- The finite block concatenation equivalence is linear over the reals. -/
theorem isLinearMap_appendEquiv {n p : ℕ} :
    IsLinearMap ℝ (Fin.appendEquiv (α := ℝ) n p) :=
  ⟨(appendLinearEquiv n p).map_add, (appendLinearEquiv n p).map_smul⟩

end Fin
