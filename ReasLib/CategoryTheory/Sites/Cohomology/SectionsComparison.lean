/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Cohomology.Presheaf.Comparison
public import ReasLib.CategoryTheory.Sites.Cohomology.Terminal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology and sections along a functor of sites

Objectwise cohomology is naturally the right derived sections functor, including when the
object universe of the site exceeds its morphism and coefficient universes.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe q u v

namespace CategoryTheory.SiteAbelianSectionsDerived

end CategoryTheory.SiteAbelianSectionsDerived

namespace CategoryTheory.SiteAbelianSectionsDerived.HPrime

variable {C D : Type q} [Category.{q} C] [Category.{q} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Cohomology over a terminal site object is ordinary global sheaf cohomology. -/
@[stacks 03YU "cohomology over a terminal object"]
noncomputable def terminalIso
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{q}]
    [HasExt.{q} (Sheaf J AddCommGrpCat.{q})]
    (T : C) (hT : IsTerminal T) (p : ℕ) :
    Sheaf.cohomologyAtObjectFunctor J T p ≅ Sheaf.functorH J p :=
  (Abelian.extFunctor p).mapIso
    (Iso.op (GrothendieckTopology.FreeAbelianYoneda.terminalIsoInteger J T hT).symm)

/- Any `sorryAx` below comes from deferred naturality or comparison laws in the imported
right-derived and cohomology-presheaf owners; the functors, components, and compositions above
are explicit data. -/

end CategoryTheory.SiteAbelianSectionsDerived.HPrime
