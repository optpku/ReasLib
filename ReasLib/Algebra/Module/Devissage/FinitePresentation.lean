/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Module.Devissage.Complete
public import ReasLib.Algebra.Module.FinitePresentation.RestrictScalars

/-!
# Finite presentation in complete module dévissages

This file records finite-presentation properties of the algebras, comparison maps, and modules
appearing in a complete module dévissage.
-/

@[expose] public section

universe u

namespace Module.Devissage.Complete

variable {R : Type u} [CommRing R] {S : FGAlgCat.{u} R}
variable {N : FGModuleCat.{u} S.obj} {r : PrimeSpectrum R}

end Module.Devissage.Complete
