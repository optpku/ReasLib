/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Hom.Bilimit
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Pith.Bilimit

/-!
# Biterminality after restricting a pseudopullback cone to the pith

This module adds the property-level consequence of the data construction in
`PseudoPullbackCone.toPith`. It is kept separate from that construction so users needing only
the pith cone do not import the bicategory of readable cone morphisms.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

namespace toPith

/- Proof strategy: apply `toPith.isBilimitOf` and then
`PseudoPullbackCone.isBiterminal_of_isBilimit` in `Pith B`. -/

/- Proof strategy: `toPith.isBilimit` preserves the represented bilimit property, then apply
`PseudoPullbackCone.isBiterminal_of_isBilimit` in the locally groupoidal bicategory `Pith B`. -/

end toPith

end Bicategory.PseudoPullbackCone

end CategoryTheory
