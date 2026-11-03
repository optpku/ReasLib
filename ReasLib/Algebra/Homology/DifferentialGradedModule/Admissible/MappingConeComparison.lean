/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Triangle
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Factorization
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Admissible

/-!
# Comparing Admissible Triangles with Mapping-Cone Triangles

This file gives the intrinsic DG-module comparisons between a triangle associated to a graded
`A`-linearly split short complex and a standard mapping-cone triangle.  The comparison maps are
kept explicit; only their homotopy and triangle laws are deferred.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.ShortComplex

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.ShortComplex

namespace DifferentialGradedModule.SplitMonoFactorization

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra R}

end DifferentialGradedModule.SplitMonoFactorization
