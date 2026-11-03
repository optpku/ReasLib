/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Ordinary
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

variable {R : Type u} [CommRing R]
variable (A B : CochainDGAlgebra.{u, v} R)
variable (hA : A.IsConcentratedInDegreeZero)

/- Lemma 22.37.4 (1) (09S8): for a DGA concentrated in degree zero, derived Morita equivalence is
characterized by a compact generator with the prescribed shifted endomorphisms. -/

#check @CategoryTheory.IsSelfOrthogonal
#check @CochainDGAlgebra.homologyZero

/- Lemma 22.37.4 (2) (09S8): the constructed equivalence sends the regular object to the chosen
generator. -/

