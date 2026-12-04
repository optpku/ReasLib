/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion.Comparison

/-!
# Čech complexes and derived ideal-power torsion

This module collects the imports for comparing two descriptions of local cohomology over a
Noetherian ring. It brings together the extended Čech complex for a finite generating family
and the derived ideal-power torsion framework.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.CechCompletion

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
