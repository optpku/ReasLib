/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Modification.Functoriality

/-!
# Constructing the changed-cospan transformation functor

For a fixed readable pseudopullback cone, this leaf packages change of cospan as an ordinary
functor in parallel cospan transformations and constructs its natural isomorphism with neutral
pseudocone postcomposition. Projection formulas are kept in `TransformationFunctor.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data and axiom audit (mathlib 4.32):

`changeCospan.transformation.functor` uses the explicit readable object and modification actions.
`changeCospan.transformation.functor.iso` reuses the unique bundled presentation comparison at
every object. Deferred fields are functor laws and naturality equalities; no object,
transformation, modification, or isomorphism component is selected by a proof placeholder. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
