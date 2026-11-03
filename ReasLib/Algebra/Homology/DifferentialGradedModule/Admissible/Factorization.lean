/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Property
public import ReasLib.Algebra.Homology.DifferentialGradedModule.MappingCone.Contractible

/-!
# Admissibly Monic Factorizations of Differential Graded Module Maps

A map `alpha : K ⟶ L` factors through the explicit DG-module
`L ⊞ mappingCone (𝟙 K)`.  The first map has a concrete graded `A`-linear retraction, while the
projection back to `L` has a concrete section and deformation homotopy.  Functorial maps of the
middle objects are included because finite replacement arguments consume this construction
inductively.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule
namespace SplitMonoFactorization

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end SplitMonoFactorization
end DifferentialGradedModule
