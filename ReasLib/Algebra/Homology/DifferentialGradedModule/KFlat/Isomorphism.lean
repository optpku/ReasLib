/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.ModuleCat.Isomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism Transport for K-Flat Differential Graded Modules

The forgetful functor sends an isomorphism of differential graded modules to an isomorphism
of their underlying cochain complexes.  Consequently DGM K-flatness and its object property
are invariant under isomorphism.
@stack 06XZ
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

namespace IsKFlat

end IsKFlat

end DifferentialGradedModule
