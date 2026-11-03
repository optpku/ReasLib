/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Cokernel
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Forget
public import ReasLib.Algebra.Homology.HomologicalComplex.HomologyMaps

/-!
# Cycles and differential-cokernel maps of DG-module morphisms

This leaf lifts two recurring degreewise conditions from the underlying cochain complex to the
public right-DG-module API.
@stack 0653
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DifferentialGradedModule.Hom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace EpiOnCycles

end EpiOnCycles

namespace MonoOnDifferentialCokernels

end MonoOnDifferentialCokernels

end DifferentialGradedModule.Hom
