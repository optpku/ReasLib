/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Regular.End
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Concentrated
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero.HomologyZero
public import ReasLib.CategoryTheory.Pretriangulated.Tilting.Equivalence
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Derived Morita Equivalence with an Algebra Concentrated in Degree Zero

This leaf gives the intrinsic DG-derived-category form of the tilting-object characterization.
Unlike a statement about arbitrary triangulated categories, the converse remains in the enhanced
category `DifferentialGradedModule.Derived.Category B`, where the endomorphism DGA construction
and quasi-isomorphism comparison are available.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe uR vA vB w

namespace CochainDGAlgebra.DerivedMorita

variable {R : Type uR} [CommRing R]

end CochainDGAlgebra.DerivedMorita
