/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.Property
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Comparison.Plus

/-!
# Bounded-below comparison for adequate cohomology

This module re-exports the object-property framework for adequate module sheaves
and the bounded-below derived comparison for weak Serre classes. The comparison
relates bounded-below complexes in the subcategory to ambient derived objects with
cohomology in the specified class.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.DerivedCategory.Plus.CohomologyIn
open AlgebraicGeometry

noncomputable section

universe u

namespace SheafOfModules.Adeq

end SheafOfModules.Adeq
