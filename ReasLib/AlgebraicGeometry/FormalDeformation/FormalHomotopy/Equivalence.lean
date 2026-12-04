/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalHomotopy
public import Mathlib.Order.Defs.Unbundled

/-!
# Formal homotopy and relation properties

This module re-exports the formal homotopy framework for complete local algebras, based on
cylinders formed from power series in finitely many variables. It also exposes Mathlib's
unbundled relation properties, including reflexivity, symmetry, and transitivity.
-/

@[expose] public section

open CategoryTheory

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat
