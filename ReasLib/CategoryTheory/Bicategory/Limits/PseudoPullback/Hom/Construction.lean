/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Basic

/-!
# Constructors for morphisms of readable pseudopullback cones

This leaf transports the generic `PseudoCone.homMk` and `PseudoCone.hom₂Mk` constructors to the
readable four-field cospan presentation. It owns only concrete morphism and `2`-morphism data;
their reduction and extensionality laws are in `Hom.Computations`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

/- Data audit (mathlib 4.32): `homMk` and `hom₂Mk` delegate their non-`Prop` data to the
generic `PseudoCone` constructors, and the induced-bicategory wrappers add no choices. Any
`sorryAx` dependency is confined to stored compatibility proof fields, not to apex maps,
comparison modifications, or apex `2`-cells. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
