/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Functor.Target

/-!
# The simplicial internal-hom bifunctor

This file packages the two variance actions of simplicial internal hom as a curried bifunctor,
contravariant in the indexing simplicial set and covariant in the target simplicial object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom

variable {C : Type uC} [Category.{vC} C]
variable [∀ U : SSet.{uS}, HasCopowers U C]
variable [∀ U : SSet.{uS}, HasInternalHoms U C]

section Construction

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Construction

end CategoryTheory.SimplicialObject.internalHom
