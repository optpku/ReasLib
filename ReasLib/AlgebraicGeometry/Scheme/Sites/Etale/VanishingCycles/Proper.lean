/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles.StalkCompatibility
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Imports for vanishing cycles of proper morphisms

This module collects the imports for geometric stalks of vanishing cycles and
proper morphisms. It also re-exports locally torsion abelian sheaves and the
construction of the full derived subcategory whose cohomology objects satisfy
a specified property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open AlgebraicGeometry.Scheme.EtaleVanishingCycles

universe u

namespace AlgebraicGeometry.Scheme.Etale

namespace Cohomology

end Cohomology

end AlgebraicGeometry.Scheme.Etale
