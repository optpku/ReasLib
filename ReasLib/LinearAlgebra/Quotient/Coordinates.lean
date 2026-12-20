/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Coordinates on quotients of finite coordinate spaces

For a submodule of a finite coordinate space over a field, compose the
quotient map with the coordinate map associated to a basis of the quotient.
The kernel of this composite is the original submodule. This construction
gives a linear map between coordinate spaces whose zero set is the submodule.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 3.4.1.
-/

public section

universe u v

variable {K : Type u} {n : Type v} [Field K] [Fintype n]

/-- Composing the quotient map by a submodule `U` of a finite coordinate space with
the coordinate map of the quotient's finite basis has kernel `U`. -/
lemma quotient_coordinate_map_ker_eq_submodule (U : Submodule K (n → K)) :
    LinearMap.ker (((Module.finBasis K ((n → K) ⧸ U)).equivFun.toLinearMap).comp U.mkQ) = U := by
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
