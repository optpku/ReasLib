module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

public section

open scoped Matrix

namespace Matrix

/-- Append the row `a` to the matrix `A` as its last row. -/
@[expose] def appendRow
    {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) (a : Fin n → α) :
    Matrix (Fin (m + 1)) (Fin n) α :=
  of (Fin.snoc (α := fun _ ↦ Fin n → α) (fun i ↦ A i) a)

/-- On the original rows, `appendRow` agrees with `A`. -/
theorem appendRow_apply_castSucc
    {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) (a : Fin n → α)
    (i : Fin m) (j : Fin n) :
    appendRow A a (Fin.castSucc i) j = A i j := by
  simp [appendRow]

/-- On the new last row, `appendRow` agrees with `a`. -/
theorem appendRow_apply_last
    {m n : ℕ} {α : Type*} (A : Matrix (Fin m) (Fin n) α) (a : Fin n → α)
    (j : Fin n) :
    appendRow A a (Fin.last m) j = a j := by
  simp [appendRow]

/-- The enlarged inequality system splits into the old system together
with the new appended-row inequality. -/
theorem appendRow_mulVec_le_zero_iff
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (a : Fin n → ℝ)
    (x : Fin n → ℝ) :
    Matrix.appendRow A a *ᵥ x ≤ 0 ↔ A *ᵥ x ≤ 0 ∧ a ⬝ᵥ x ≤ 0 := by
  constructor
  · intro hx
    constructor
    · intro i
      -- Restrict the enlarged inequality to an old row.
      simpa [Matrix.mulVec, appendRow_apply_castSucc] using hx i.castSucc
    · -- Evaluate the enlarged inequality on the newly appended row.
      simpa [Matrix.mulVec, appendRow_apply_last] using hx (Fin.last m)
  · rintro ⟨hA, ha⟩
    intro i
    -- Every row of the enlarged matrix is either an old row or the new final row.
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simpa [Matrix.mulVec, appendRow_apply_castSucc] using hA j
    · simpa [Matrix.mulVec, appendRow_apply_last] using ha

end Matrix
