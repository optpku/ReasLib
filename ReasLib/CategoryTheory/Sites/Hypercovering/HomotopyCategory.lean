/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyCategory
public import ReasLib.CategoryTheory.Sites.Hypercovering.Category
public import ReasLib.CategoryTheory.Sites.Hypercovering.Refinement

/-!
# The homotopy category of fixed-target hypercoverings

Morphisms of fixed-target hypercoverings are identified when their underlying simplicial maps
are connected by zigzag simplicial homotopies.  This is the reusable index category underlying
hypercovering descent and hypercovering Cech cohomology.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Hypercovering

open CategoryTheory.Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] [HasPullbacks C]
variable {J : GrothendieckTopology C} {X : C}

namespace HomotopyCategory

end HomotopyCategory

end CategoryTheory.Hypercovering
