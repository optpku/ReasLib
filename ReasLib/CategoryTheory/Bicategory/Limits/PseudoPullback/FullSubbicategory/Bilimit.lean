/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bilimit transfer for full-subbicategory pseudopullback cones

This leaf contains the universal-property layer for `PseudoPullbackCone.inFull`. Concrete cone
data and their ambient readouts are owned by `FullSubbicategory.Basic`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u w' v' u'

namespace CategoryTheory

open Bicategory

namespace Bicategory.PseudoPullbackCone

variable {B : Type u} [Bicategory.{w, v} B]
variable {C : Type u'} [Bicategory.{w', v'} C]
variable (P : ObjectProperty C)

variable {X Y Z : P.FullSubbicategory}
variable {f : X ⟶ Z} {g : Y ⟶ Z}

/- The instance defers only the universal-property proof; no cone data are selected here. -/

end Bicategory.PseudoPullbackCone

end CategoryTheory
