/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/
/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Basic

/-!
# Ordered pairs of distinct finite indices

These are the arcs of a loopless complete directed graph. Both directions
are retained, as needed for ordering variables in scheduling and for
tour variables in the asymmetric traveling salesman problem.
-/

@[expose] public section

/-- An ordered pair of distinct elements of `Fin n`. -/
abbrev Fin.DirectedPair (n : ℕ) := { ij : Fin n × Fin n // ij.1 ≠ ij.2 }

namespace Fin.DirectedPair

variable {n : ℕ}

/-- A directed pair with the given distinct endpoints. -/
def ofNe (i j : Fin n) (hij : i ≠ j) : DirectedPair n := ⟨(i, j), hij⟩

/-- Reverse the direction of the pair. -/
def reverse (a : DirectedPair n) : DirectedPair n :=
  ⟨(a.1.2, a.1.1), a.2.symm⟩

/-- The initial endpoint. -/
def tail (a : DirectedPair n) : Fin n := a.1.1

/-- The terminal endpoint. -/
def head (a : DirectedPair n) : Fin n := a.1.2

/-- Reversing twice restores the ordered pair. -/
theorem reverse_reverse (a : DirectedPair n) : reverse (reverse a) = a := by
  apply Subtype.ext
  rfl

/-- An arc starting at a fixed vertex must end elsewhere. -/
theorem head_ne_of_tail_eq {root : Fin n} {a : DirectedPair n} (htail : a.tail = root) :
    a.head ≠ root :=
  fun hhead ↦ a.2 (htail.trans hhead.symm)

/-- An arc ending at a fixed vertex must start elsewhere. -/
theorem tail_ne_of_head_eq {root : Fin n} {a : DirectedPair n} (hhead : a.head = root) :
    a.tail ≠ root :=
  fun htail ↦ a.2 (htail.trans hhead.symm)

end Fin.DirectedPair
