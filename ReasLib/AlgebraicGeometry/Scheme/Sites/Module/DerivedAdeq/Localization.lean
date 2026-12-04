/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Localization.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.Sheaf
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.DerivedAdeq.Adjunction

/-!
# Localization and parasitic cohomology for derived adequate modules

This module re-exports the derived association–restriction adjunction,
parasitic sheaves, and closure properties of complexes defined by conditions
on their cohomology. It also supplies the Verdier quotient construction,
which localizes at morphisms whose cones belong to the given triangulated
subcategory.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace SheafOfModules

namespace DerivedAdeq

namespace Parasitic

end Parasitic

end DerivedAdeq

end SheafOfModules

end
