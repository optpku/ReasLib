/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Sheaves.OpenCover.Gluing

/-!
# Morphisms glued from an open cover

This module owns the cover-indexed form of the local-morphism condition for sheaves.  It uses the
generic `IsOpenEmbedding.sheafPullback` restrictions already owned by the open-cover gluing API,
so it applies to arbitrary coefficient categories and does not introduce a second pullback model.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open TopologicalSpace.Opens

noncomputable section

universe u v w

namespace TopCat.Sheaf.OpenCover

variable {X : TopCat.{u}} {C : Type v} [Category.{u} C]
variable {ι : Type w}

/-- A family of morphisms between the restrictions of two `C`-valued sheaves to an indexed open
family. -/
abbrev LocalHom (U : ι → Opens X) (F G : TopCat.Sheaf C X) :=
  ∀ i,
    (restrictToOpen (C := C) (U i)).obj F ⟶
      (restrictToOpen (C := C) (U i)).obj G

namespace LocalHom

/-- Restrict a global morphism of sheaves to every member of an indexed open family. -/
def restrict (U : ι → Opens X) {F G : TopCat.Sheaf C X} (f : F ⟶ G) :
    LocalHom U F G :=
  fun i ↦ (restrictToOpen (C := C) (U i)).map f

end LocalHom

end TopCat.Sheaf.OpenCover

end
