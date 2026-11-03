/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Cech.Refinement

/-!
# Maps in the fixed-target Cech refinement diagram

The coefficient-valued refinement diagram is owned by `Cech.Refinement` as the pullback of the
presheaf-target diagram.  This leaf exposes its morphisms with fixed-target names.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits

namespace Hypercovering.Cech

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasPullbacks C]
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {X : C}

end Hypercovering.Cech

end CategoryTheory
