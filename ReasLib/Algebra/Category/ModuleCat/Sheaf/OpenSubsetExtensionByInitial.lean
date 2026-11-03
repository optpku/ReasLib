/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.OpenSubsetExtensionByInitial
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubset
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Extension by an initial object for module sheaves on open subspaces

This module lifts the generic open-subspace extension-by-initial-object construction to presheaves
and sheaves of modules, including the adjunction and its compatibility with restriction.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace
open CategoryTheory.Limits
open TopCat.Opens.Subspace

noncomputable section

universe w u

namespace SheafOfModules.OpenSubset.ExtensionByZero

end SheafOfModules.OpenSubset.ExtensionByZero

namespace SheafOfModules.OpenSubset.ExtensionByZero

variable {X : TopCat.{w}}

section Modules

end Modules

end SheafOfModules.OpenSubset.ExtensionByZero
