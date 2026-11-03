/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance

/-!
# Simplicial internal hom as a functor in the target

For a fixed indexing simplicial set, this file bundles postcomposition into a target functor.
It also bundles precomposition by an indexing map into a natural transformation between such
target functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject

variable {C : Type uC} [Category.{vC} C]

section TargetFunctor

variable (U : SSet.{uS}) [HasCopowers U C] [HasInternalHoms U C]

end TargetFunctor

section IndexNaturalTransformation

variable {U V : SSet.{uS}} (a : U ⟶ V)
variable [HasCopowers U C] [HasCopowers V C]
variable [HasInternalHoms U C] [HasInternalHoms V C]

end IndexNaturalTransformation

end CategoryTheory.SimplicialObject
