module

public import Mathlib.Basic.Countable.Basic

@[expose] public section

/-- The lattice `ℤ^d`, realized as integer-valued functions on `Fin d`. -/
abbrev LatticePoint (d : ℕ) := Fin d → ℤ
