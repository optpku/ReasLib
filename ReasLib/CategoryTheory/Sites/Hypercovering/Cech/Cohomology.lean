/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Ulift
public import ReasLib.CategoryTheory.Sites.Hypercovering.Presheaf.Augmentation
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Cech.Refinement

/-!
# Fixed-target hypercovering Cech cohomology

The presheaf-target Cech construction is the primary owner.  This leaf specializes it along
`Hypercovering.toPresheafTargetFunctor` and retains only the fixed-target product-sections and
represented-target consequences.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering.Cech

open AlgebraicTopology Limits Opposite

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max w v}]
variable {X : C}

end CategoryTheory.Hypercovering.Cech
