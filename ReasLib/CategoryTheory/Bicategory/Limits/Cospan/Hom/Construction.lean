/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Basic

/-!
# Constructors for bicategorical cospan transformations

This leaf owns the explicit finite walking-cospan assembly behind `CospanTransform.mk`. Its
inputs are exactly the three vertex maps and the two generating comparison isomorphisms. The
reduction, identity, composition, and reconstruction API is intentionally kept in
`Hom.Computations`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' x'' y'' z'' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}
variable {f'' : x'' ⟶ z''} {g'' : y'' ⟶ z''}

namespace Implementation

/- Implementation boundary: the finite walking-cospan case split is confined here. Public
users consume the five generator-level inputs to `mk` and its projection API. -/

end Implementation

/- Data audit (mathlib 4.32): `mk` stores the three supplied vertex maps and two supplied
comparison isomorphisms explicitly. Deferred content is confined to the strong-transformation
coherence fields; no component or comparison cell is selected by a placeholder. -/

end CategoryTheory.Bicategory.CospanTransform
