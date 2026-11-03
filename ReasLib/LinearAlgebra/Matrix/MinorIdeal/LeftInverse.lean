/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Basic

/-!
# Determinantal ideals and scalar left inverses

This leaf records the rectangular-matrix criterion relating maximal minors to
a left inverse up to a scalar.  It is independent of any presentation or
Jacobian application.
-/

@[expose] public section

universe u v

namespace Matrix.MinorIdeal

variable {R : Type u} [CommRing R]
variable {ι : Type v} [Fintype ι]
variable {m : ℕ}

end Matrix.MinorIdeal
