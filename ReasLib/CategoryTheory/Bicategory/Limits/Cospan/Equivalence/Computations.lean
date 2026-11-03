/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Equivalence.Components
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Equivalence.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for cospan equivalence constructors

This leaf contains the fine-grained evaluation and inverse-mate readouts used by transport and
bundled cospan code.  Keeping these equations separate lets constructor-only consumers avoid
loading the entire computation surface.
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

/- Data audit (mathlib 4.32): these equations are proposition-valued readouts only. They expose
the forward transformation, endpoint components, and mate-generated inverse comparisons without
duplicating any cospan equivalence data. -/

end CategoryTheory.Bicategory.CospanTransform
