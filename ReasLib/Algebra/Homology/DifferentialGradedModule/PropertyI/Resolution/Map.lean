/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyI.Resolution
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of property I resolutions

A map of resolutions records a strict map between the resolving DG modules together with its
compatibility with the maps from the original modules.  No existence theorem is asserted for
arbitrary fixed resolutions: downstream constructions consume a compatible map when one is
available, while change-of-resolution comparisons live canonically in the localized category.
-/

@[expose] public section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.PropertyI.Resolution

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

namespace Map

end Map

end DifferentialGradedModule.PropertyI.Resolution
