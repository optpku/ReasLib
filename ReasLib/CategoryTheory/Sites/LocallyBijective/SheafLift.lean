/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Maps into sheaves along a locally bijective presheaf map

The actual inverse to precomposition glues the supplied sheaf's images of
local preimages. No assumption about the existence of sheafification, or an
inequality between the site and value universes, is required.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Presheaf.LocallyBijective

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable {F G : Cᵒᵖ ⥤ Type w} (η : F ⟶ G)

/-- A local preimage is mapped by the original supplied map into the target sheaf. -/
def liftFamily (Z : Cᵒᵖ ⥤ Type w) (f : F ⟶ Z) {U : C} (s : G.obj (op U)) :
    Presieve.FamilyOfElements Z (Presheaf.imageSieve η s).arrows :=
  fun _ g hg ↦ f.app _ (Presheaf.localPreimage η s g hg)

end CategoryTheory.Presheaf.LocallyBijective
