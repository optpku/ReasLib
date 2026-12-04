/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.DerivedTorsion.Comparison
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding

/-!
# Quotients and derived torsion in local cohomology

This module re-exports ideal-power torsion, its derived functor, and the
comparison infrastructure for their cohomology. It also exposes the canonical
embedding that views a module, such as a quotient by an ideal power, as a
complex concentrated in degree zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
