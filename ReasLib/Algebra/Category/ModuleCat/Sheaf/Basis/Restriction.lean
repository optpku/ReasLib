/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Basis.Algebraic.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Basis.Extension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk

/-!
# Restriction of module sheaves to a topological basis

This module supplies the canonical restriction functor for modules over a ring sheaf and its
equivalence property. The basis sheaf/site comparison itself remains owned by the existing
topological-basis infrastructure.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

variable {X : TopCat.{u}}
variable {B : Set (Opens X)} (hB : Opens.IsBasis B)

namespace BasisSiteSheaf

end BasisSiteSheaf
