/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom

/-!
# The Base-Ring Map of a Cochain DGA

Every cochain differential graded algebra over `R` receives a canonical DGA homomorphism from
`R`, regarded as a DGA concentrated in degree zero.  This leaf owns that map and its naturality;
change-of-rings constructions can therefore depend on a named algebra map instead of rebuilding
the scalar action locally.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace CochainDGAlgebra.Hom

variable {R : Type u} [CommRing R]

/-- Multiplication of the unit by a scalar, as a linear map into degree zero of a cochain DGA. -/
def baseLinearMap (A : CochainDGAlgebra.{u, v} R) : R →ₗ[R] A.X 0 :=
  (LinearMap.id : R →ₗ[R] R).smulRight A.one

end CochainDGAlgebra.Hom
