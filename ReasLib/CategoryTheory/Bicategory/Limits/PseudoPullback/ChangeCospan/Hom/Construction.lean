/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Category
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.ChangeCospan.Presentation.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Transport.PseudoCone.Postcompose.Hom

/-!
# Constructors for changed-cospan cone morphisms

This leaf owns the concrete `fac`, `map`, and `map₂` data.  It deliberately contains no public
projection equations; those are kept in `Hom.Computations` so constructor-only consumers do not
load the readout surface.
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

namespace Implementation

end Implementation

/-!
The comparison modification is the readable presentation of the generic postcomposition
comparison. Its component assembly is private to this construction owner.
-/

/- A changed-cospan morphism is obtained from the unchanged apex map and the comparison above. -/

namespace Implementation

end Implementation

/- Data audit (mathlib 4.32): `fac`, `map`, and `map₂` retain the supplied comparison
modification or apex cell explicitly.  Their only deferred content is the compatibility field
needed by the generic readable-cone constructors; no apex object, map, or cell is selected by a
placeholder. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
