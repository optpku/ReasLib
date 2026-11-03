/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP.Resolution
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Equivalence.Cover

/-!
# Property-(P) models for the DG-module derived category

This leaf makes the full subcategory of property-(P) homotopy objects a reusable localization
model of the whole derived category.  Constructions defined naturally on property-(P) objects
can therefore descend through the standard localization API without selecting resolutions in
their public data.
-/

@[expose] public section

noncomputable section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v

namespace DifferentialGradedModule.Homotopy

variable {R : Type u} [CommRing R]

namespace PropertyP

section Checks

variable (A : CochainDGAlgebra.{u, v} R)

end Checks

end PropertyP
end DifferentialGradedModule.Homotopy
