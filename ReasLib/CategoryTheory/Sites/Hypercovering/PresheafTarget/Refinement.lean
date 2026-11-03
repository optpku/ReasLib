/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyCategory
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Category
public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.Terminal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Refinements of presheaf-target hypercoverings

Augmentation-preserving maps are identified up to zigzag simplicial homotopy.  Reversing the
resulting homotopy category gives the refinement category used by hypercovering Čech cohomology.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.HypercoveringOf

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}
variable {𝒢 : Cᵒᵖ ⥤ Type (max w v)}

namespace HomotopyCategory

end HomotopyCategory

namespace Terminal

end Terminal

end CategoryTheory.HypercoveringOf
