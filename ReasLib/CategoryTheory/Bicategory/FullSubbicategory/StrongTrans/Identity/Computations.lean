/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.StrongTrans.Identity
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Computations for identity strong transformations on full subbicategories

This leaf exposes the ambient `2`-cells underlying the naturality isomorphisms of the canonical
`toId` and `fromId` lifts.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.ObjectProperty.FullSubbicategory.StrongTrans

variable {D : Type u} [Bicategory.{w, v} D]
variable {P : ObjectProperty D}

end CategoryTheory.ObjectProperty.FullSubbicategory.StrongTrans
