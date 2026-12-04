/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy

/-!
# Adequacy on standard scheme sites

This module brings together module sheaves on ringed sites, the structure sheaves
and chosen presentations of standard scheme sites, and covering families. It also
re-exports the algebraic notions of adequacy and linear adequacy, expressed by
kernel presentations using modules and finite free modules, respectively.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u z

namespace SheafOfModules

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules
