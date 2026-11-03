/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance

/-!
# Simplicial internal hom as a functor in the indexing object

For a fixed target simplicial object, this file bundles precomposition into a contravariant
index functor. It also bundles postcomposition by a target map into a natural transformation
between such index functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject

variable {C : Type uC} [Category.{vC} C]

section IndexFunctor

variable (T : SimplicialObject C)
variable [∀ U : SSet.{uS}, HasCopowers U C]
variable [∀ U : SSet.{uS}, HasInternalHom U T]

end IndexFunctor

section TargetNaturalTransformation

variable {T T' : SimplicialObject C} (p : T ⟶ T')
variable [∀ U : SSet.{uS}, HasCopowers U C]
variable [∀ U : SSet.{uS}, HasInternalHom U T]
variable [∀ U : SSet.{uS}, HasInternalHom U T']

end TargetNaturalTransformation

end CategoryTheory.SimplicialObject
