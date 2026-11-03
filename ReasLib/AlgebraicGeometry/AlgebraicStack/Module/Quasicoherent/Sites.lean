/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.LowerShriek
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Quasicoherent

/-!
# Quasi-coherent modules on the étale, lisse-étale, and flat-fppf sites

The category `QCoh(𝒪_X)` of an algebraic stack may be read on the associated
étale site, and likewise after restriction to the lisse-étale and flat-fppf
sites. These are the full subcategories of `SheafOfModules.IsQuasicoherent`
on the corresponding module categories.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace etaleQCoh

end etaleQCoh

namespace lisseEtaleQCoh

end lisseEtaleQCoh

namespace flatFppfQCoh

end flatFppfQCoh

end AlgebraicGeometry.AlgebraicStack
