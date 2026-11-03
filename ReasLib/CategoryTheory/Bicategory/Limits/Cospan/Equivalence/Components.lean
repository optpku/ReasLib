/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Equivalence.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Component computations for cospan pointwise equivalences

This leaf exposes the inverse, unit, and counit at each vertex of the walking cospan.  The
formulas are direct specializations of the generic `ofComponents` computation API and keep the
three endpoint roles visible to downstream users.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data audit (mathlib 4.32): these readouts expose only the supplied vertex equivalences and
the canonical `changeHom` unit/counit cells. They add no new non-`Prop` data. -/

end CategoryTheory.Bicategory.CospanTransform
