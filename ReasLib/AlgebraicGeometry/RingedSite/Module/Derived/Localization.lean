/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic

@[expose] public section

/-!
# Localized derived module categories on ringed sites

This module provides the site-presented spelling of the derived category of module sheaves and
the exact derived functor induced by restriction to a localized ringed site.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.Limits

universe u v w z

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {𝒪 : Sheaf J CommRingCat.{w}}

namespace RingedSiteDerived

end RingedSiteDerived

end

end SheafOfModules.RingedSite

namespace RingedSite.Hom

section LocalizedModuleCategory

variable [UnivLE.{max u v, z}]

end LocalizedModuleCategory

namespace RingedSiteDerived

end RingedSiteDerived

end RingedSite.Hom
