/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InverseImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent.FppfSheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Single
public import ReasLib.AlgebraicGeometry.RingedSite.Module.UniverseLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact

/-!
# Modules on the fppf and étale sites of categories fibered in groupoids

This module re-exports results on flat base change, direct and inverse images of modules,
and fppf descent for locally quasi-coherent modules on the étale site. It also collects
results on universe lifts of ringed-site modules, Grothendieck categories of sheaves of
modules, and the passage from modules and exact functors to derived categories.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace FppfEtale

end FppfEtale

end AlgebraicGeometry.GroupoidsOver
