/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.HomotopyCategory
public import ReasLib.CategoryTheory.Sites.Hypercovering.Presheaf.Augmentation
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Refinement
public import ReasLib.CategoryTheory.Sites.Hypercovering.Product
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-target refinements as presheaf-target refinements

The canonical functor from fixed-target hypercoverings to hypercoverings of the represented
target preserves simplicial homotopy.  It therefore descends once to homotopy categories, and
after taking opposites supplies the reusable bridge between the two refinement categories.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

open Limits Opposite

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C} {X : C}

namespace RawRefinement

end RawRefinement

namespace HomotopyCategory

end HomotopyCategory

namespace RefinementCategory

end RefinementCategory

end CategoryTheory.Hypercovering
