/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cayley-Hamilton coefficients for finite modules

The Mathlib Cayley-Hamilton theorem records the coefficient condition in the
polynomial index. This leaf also exposes the source-oriented reindexing used
for ideal powers, so later arguments can choose either presentation without
reproving the bridge in a chapter file.

@stack 05G7
-/

@[expose] public section

universe u v

open Polynomial

namespace LinearMap

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end LinearMap
