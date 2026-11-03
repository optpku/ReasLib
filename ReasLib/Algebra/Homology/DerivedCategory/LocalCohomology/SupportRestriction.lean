/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Inclusion

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace Module

variable {A : Type u} [CommRing A]

end Module

namespace CategoryTheory.DerivedCategory

variable {A : Type u} [CommRing A]

namespace IdealPowerTorsion

end IdealPowerTorsion

namespace LocalCohomology

end LocalCohomology

end CategoryTheory.DerivedCategory
