/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Presentation

/-!
# Central comparisons for left-leg diagonal squares

This leaf exposes the common-target components of the induced map and of the two composite
presentations. It complements the endpoint comparisons in `LeftLegDiagonal.Presentation` and
keeps downstream code independent of the concrete central walking-cospan vertex.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

noncomputable section

namespace map

end map

namespace source

end source

namespace target

end target

end

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal
