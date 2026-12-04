/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.IdealComplement

/-!
# Cohomological dimension and ideal complements

This module reexports the definition of local cohomological dimension together with the
ideal-complement cohomology interface. The latter includes the degreewise local cohomology
modules with support in an ideal's zero locus, obtained by applying a
local cohomology functor to the module in degree zero and taking cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.DerivedCategory AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A]

end Ideal.LocalCohomology
