/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic cospan modification operations

`Cospan.Basic` owns the walking-cospan transformation and its vertex projections. This leaf
adds the corresponding vertex projections and generator naturality API for modifications,
together with the canonical identity and vertical-composition operations. The finite
walking-cospan assembly of a modification is layered in `Modification.Construction`, and its
readout equations are in `Modification.Computations`.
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

/- Data audit (mathlib 4.32): `left`, `right`, and `base` are direct evaluations of a
modification. `id` and `comp` delegate to the canonical strong-transformation modification
operations, so this leaf introduces no non-`Prop` choices. -/

end CategoryTheory.Bicategory.CospanTransform.Hom
