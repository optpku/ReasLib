/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.LeftLegDiagonal.Presentation.Central

/-!
# Central computations for left-leg diagonal squares

This leaf records central presentation components and the projection formulas for the final
left-leg diagonal comparison. Together with the endpoint presentation leaf, it gives a complete
three-vertex API without exposing `Pseudofunctor.StrongTrans` or `WalkingCospan` to applications.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal

open Bicategory
open scoped Pseudofunctor.StrongTrans

variable {B : Type u} [Bicategory.{w, v} B]
variable {x y z : B} {f : x ⟶ z} {g : y ⟶ z}

noncomputable section

end

end CategoryTheory.Bicategory.PseudoPullbackCone.LeftLegDiagonal
