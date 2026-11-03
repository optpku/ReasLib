/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Diagonal
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor

/-!
# Hochschild Cohomology of a Differential Graded Algebra

Hochschild cohomology with coefficients is the shifted Hom from the diagonal bimodule in the
derived category of bimodules.  This formulation keeps coefficients primary and makes
invariance under a diagonal-preserving equivalence a direct specialization of shifted-Hom
transport.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainDGAlgebra.Hochschild

variable {R : Type u} [CommRing R]

end CochainDGAlgebra.Hochschild
