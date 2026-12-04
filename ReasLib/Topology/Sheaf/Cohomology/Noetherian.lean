/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.Sheaves.Abelian

/-!
# Sheaf cohomology and Noetherian spaces

This module reexports the Ext construction of abelian sheaf cohomology,
including its cohomology presheaves, together with the theory of Noetherian
topological spaces and their Krull dimension. Noetherianity expresses the
ascending chain condition on opens and is equivalent to compactness of every
open subset.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace TopCat

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} [NoetherianSpace X]
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [HasExt.{u} (X.Sheaf AddCommGrpCat.{u})]

end CategoryTheory.Sheaf
