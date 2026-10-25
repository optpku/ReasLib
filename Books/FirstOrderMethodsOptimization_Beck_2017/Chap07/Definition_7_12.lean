module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace


public import ReasLib.Geometry.Convex.Matrix.Spectahedron

@[expose] public section

notation "γ[" n "]" => spectahedron n

/- Definition 7.12: the spectahedron `γ[n]` is the set of positive semidefinite real `n × n`
matrices with trace equal to `1`. -/
#check (spectahedron : (n : ℕ) → Set (Matrix (Fin n) (Fin n) ℝ))

/- Definition 7.12: membership in the spectahedron means positive semidefiniteness together
with unit trace. -/
#check (mem_spectahedron_iff : ∀ {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ),
  X ∈ γ[n] ↔ X.PosSemidef ∧ Matrix.trace X = 1)
