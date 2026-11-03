/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.MapCospan.Projections
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Hom.Computations

/-!
# Presentations for left-leg diagonal squares

This leaf contains the explicit source/target cone presentations, their bilimit uniqueness
comparisons, and the resulting canonical comparison and square. The construction data itself is
defined in `Construction`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

noncomputable section
namespace map

end map

namespace source

end source

namespace target

end target

namespace presentation.left

end presentation.left

namespace presentation.right

end presentation.right

namespace comparison

end comparison

end

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal
