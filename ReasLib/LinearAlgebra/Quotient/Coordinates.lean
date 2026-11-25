module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic

public section

universe u v

variable {K : Type u} {n : Type v} [Field K] [Fintype n]

/-- Composing the quotient map by a submodule `U` of a finite coordinate space with
the coordinate map of the quotient's finite basis has kernel `U`. -/
lemma quotient_coordinate_map_ker_eq_submodule (U : Submodule K (n → K)) :
    LinearMap.ker (((Module.finBasis K ((n → K) ⧸ U)).equivFun.toLinearMap).comp U.mkQ) = U := by
  rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]
