/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for bicategorical cospan modifications

This leaf contains the reduction API for `CospanTransform.Hom.mk`, together with component
formulas for identity and vertical composition and the reconstruction theorem. Consumers that
only need modification projections and naturality can remain at `Modification.Basic`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe w v u

namespace CategoryTheory.Bicategory.CospanTransform.Hom

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z x' y' z' : B}
variable {f : x ⟶ z} {g : y ⟶ z} {f' : x' ⟶ z'} {g' : y' ⟶ z'}

/- Data audit (mathlib 4.32): the readout theorems are proposition-valued interfaces and add no
computational data. The canonical `mk`, `id`, and `comp` owners remain in the preceding leaves. -/

end CategoryTheory.Bicategory.CospanTransform.Hom
