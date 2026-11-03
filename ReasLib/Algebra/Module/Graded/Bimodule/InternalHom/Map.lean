/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Bimodule.Category
public import ReasLib.Algebra.Module.Graded.Bimodule.InternalHom

/-!
# Maps on Graded Internal Hom

The graded internal Hom is contravariant in its bimodule source and covariant in its right
graded-module target.  This file constructs both actions degree by degree, extends them across
the finite direct sum of homogeneous maps, and then lifts them to canonical degree-zero maps
between the wrapped internal-Hom objects.
-/

@[expose] public section

noncomputable section

namespace GradedModule.InternalHom

open CategoryTheory
open scoped DirectSum

universe i u v w y z

variable {ι : Type i} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

variable {N N' N'' : Bimodule.{i, y, w, v, u} 𝒜 𝒝}
variable {P P' P'' : Right.{i, z, w, u} 𝒝}

namespace DegreeZero

end DegreeZero

end GradedModule.InternalHom
