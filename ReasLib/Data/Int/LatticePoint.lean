/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Countable.Basic

/-!
# Integer lattice points

`LatticePoint d` represents the integer lattice `ℤ^d` as tuples with
coordinates indexed by `Fin d`. This is the lattice of sites used in
the percolation construction.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

@[expose] public section

/-- The lattice `ℤ^d`, realized as integer-valued functions on `Fin d`. -/
abbrev LatticePoint (d : ℕ) := Fin d → ℤ
