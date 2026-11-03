/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Bimodule.Hom
public import ReasLib.Algebra.Module.Graded.Bimodule.Category

/-!
# Forgetting the Grading on Bimodule Morphisms

This file connects degree-zero morphisms of graded bimodules to the universe-polymorphic concrete
morphisms of their underlying algebra bimodules.  It is kept out of the category owner so that
users of the graded category do not acquire a dependency on the concrete ordinary presentation.
-/

@[expose] public section

noncomputable section

namespace GradedModule.Bimodule.Hom

universe x y w v u

variable {ι : Type x} [DecidableEq ι] [AddCommMonoid ι]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {B : Type w} [Ring B] [Algebra R B]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
variable {𝒝 : ι → Submodule R B} [GradedAlgebra 𝒝]

end GradedModule.Bimodule.Hom
