/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sections.BaseChange
public import ReasLib.Algebra.Category.Ring.Presheaf.Flat
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre.NaturalTransformation
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Exact
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived modules on a category with the chaotic topology

This leaf owns the canonical section and restriction functors used to specialize the
comparison-defined quasi-coherent subcategory to a sheaf of rings on the chaotic site.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open SheafOfModules.RingedSite

universe u v w

namespace CategoryTheory.ModulesOnCategory

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Sheaf (⊥ : GrothendieckTopology C) CommRingCat.{max (max u v) w})
variable [((⊥ : GrothendieckTopology C)).HasSheafCompose
  (forget₂ CommRingCat.{max (max u v) w} RingCat.{max (max u v) w})]

/-- Sections at `U` for modules over a sheaf of rings on the chaotic site. -/
@[stacks 0GYV "chaotic-site sections"]
abbrev chaoticSections (U : C) :
    ringedSiteModuleCategory.{u, v, max (max u v) w, max (max u v) w}
      (⊥ : GrothendieckTopology C) 𝒪 ⥤
      ModuleCat.{max (max u v) w} (𝒪.1.obj (op U)) :=
  SheafOfModules.evaluation (CategoryTheory.Sheaf.ringSheafOfComm (J := (⊥ : GrothendieckTopology C)) 𝒪) (op U)

section Derived

end Derived

namespace Chaotic

end Chaotic

end CategoryTheory.ModulesOnCategory
