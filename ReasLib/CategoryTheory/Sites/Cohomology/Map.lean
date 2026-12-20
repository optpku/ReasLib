/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps on site cohomology

For abelian sheaves on a site, the objectwise morphism on the cohomology presheaf
is evaluated at an explicit site object. This also specializes to global cohomology
by evaluation at a terminal object.
-/

@[expose] public section

open CategoryTheory
open Opposite

noncomputable section

universe z w u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasExt.{z} (Sheaf J AddCommGrpCat.{w})]

/-- The morphism on degree-`i` cohomology over a site object `U` induced by a morphism
`φ : F ⟶ G` of abelian sheaves. -/
@[stacks 01FA "objectwise cohomology map"]
noncomputable abbrev cohomologyMap
    {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G) (i : ℕ) (U : C) :
    F.H' i U ⟶ G.H' i U :=
  ((cohomologyPresheafFunctor J i).map φ).app (op U)

end CategoryTheory.Sheaf
