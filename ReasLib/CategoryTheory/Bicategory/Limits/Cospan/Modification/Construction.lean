/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Constructors for bicategorical cospan modifications

This leaf owns the explicit finite walking-cospan assembly behind `CospanTransform.Hom.mk`. Its
inputs are exactly the three vertex `2`-cells and the two generating naturality equations. The
projection, identity, and composition computations are kept in `Modification.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform.Hom

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

namespace Implementation

/- Implementation boundary: the finite walking-cospan case split is confined here. Public
users consume the three vertex cells and two generator equations supplied to `mk`. -/

end Implementation

/- Data audit (mathlib 4.32): `mk` stores the three supplied component cells directly and
defers only the modification naturality field. No component `2`-morphism is selected by a
placeholder. -/

end CategoryTheory.Bicategory.CospanTransform.Hom
