/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Internal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Subobject.Lattice
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck

/-!
# Local sections of additive sheaf subobjects

For a sheaf of abelian groups on a small site, `ContainsSections` expresses that a
subobject contains a family of sections, each over its own object of the site.
Each section must lie in the image of the subobject inclusion evaluated over
that object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf Opposite

noncomputable section

universe u

namespace CategoryTheory.Sheaf.AddCommGrpSubobject

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable {I : Type u}

/-- An additive-sheaf subobject contains specified local sections when each section lifts
through its inclusion. -/
def ContainsSections {F : Sheaf J AddCommGrpCat.{u}}
    (G : Subobject F) (U : I → C) (s : ∀ a, F.1.obj (op (U a))) : Prop :=
  ∀ a, ∃ x : (G : Sheaf J AddCommGrpCat.{u}).1.obj (op (U a)),
    (G.arrow.hom.app (op (U a))).hom x = s a

end CategoryTheory.Sheaf.AddCommGrpSubobject
