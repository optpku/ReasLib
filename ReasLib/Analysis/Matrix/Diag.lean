module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Generalized diagonal matrices

An `m × n` real matrix is generalized diagonal when every entry outside the
main diagonal vanishes.
-/

namespace Matrix

/-- A real `m × n` matrix is generalized diagonal when every entry outside the
main diagonal vanishes. -/
public def IsGeneralizedDiag {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i : Fin m, ∀ j : Fin n, (i : ℕ) ≠ (j : ℕ) → X i j = 0

/-- A square real matrix is generalized diagonal exactly when it is diagonal,
i.e. its `Matrix.IsDiag` predicate holds. -/
public theorem isGeneralizedDiag_iff_isDiag {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    X.IsGeneralizedDiag ↔ X.IsDiag := by
  unfold IsGeneralizedDiag IsDiag
  constructor
  · intro h i j hij
    exact h i j (Fin.val_injective.ne_iff.mpr hij)
  · intro h i j hij
    exact h (i := i) (j := j) (Fin.val_injective.ne_iff.mp hij)

end Matrix
