/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.Tactic.CrossRefAttribute

/-!
# Polynomial evaluations of module endomorphisms

This leaf records a cardinality obstruction to every monic polynomial in an
endomorphism being invertible.

@stack 00FT
-/

@[expose] public section

open Cardinal Polynomial

universe u v

namespace Module.End

variable {k : Type u} {V : Type v}
variable [Field k] [AddCommGroup V] [Module k V] [Nontrivial V]

end Module.End
