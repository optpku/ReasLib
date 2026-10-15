module
public import Mathlib


public import ReasLib.Analysis.Matrix.Diag

@[expose] public section

/- Definition 7.17: a real `m × n` matrix is generalized diagonal when every entry outside the
main diagonal vanishes, and a square real matrix is generalized diagonal exactly when it is
diagonal in the standard mathlib sense. -/
#check (Matrix.IsGeneralizedDiag : ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Prop)

/- Definition 7.17: a square real matrix is generalized diagonal exactly when it is diagonal in
the standard mathlib sense. -/
#check (Matrix.isGeneralizedDiag_iff_isDiag : ∀ {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ),
  X.IsGeneralizedDiag ↔ X.IsDiag)
