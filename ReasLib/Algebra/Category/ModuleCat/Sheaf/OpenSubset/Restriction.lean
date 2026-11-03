/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubset
public import ReasLib.Algebra.Category.Ring.Sheaf.OpenSubset

/-!
# Restriction of module sheaves between open subspaces

This module owns restriction between nested open subspaces, its coherent composition maps, the
open-immersion presentation, and the comparison after forgetting to additive sheaves.  It is
independent of any chosen covering family.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace Topology
open CategoryTheory.Presheaf
open TopologicalSpace.Opens
open TopCat.Opens.Subspace

noncomputable section

universe w u

section

variable {X : TopCat.{w}} {ι : Type u} {U : ι → Opens X}

open scoped TopCat
open TopCat.Sheaf.OpenSubset TopCat.Sheaf.OpenSubset.Restriction

namespace SheafOfModules.OpenSubset.Restriction

end SheafOfModules.OpenSubset.Restriction
