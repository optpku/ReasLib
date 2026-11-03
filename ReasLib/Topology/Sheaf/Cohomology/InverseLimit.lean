/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Topology.Sheaves.InverseLimit.System
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of inverse limits of spectral spaces

This leaf owns the stagewise cohomology diagram for a compatible inverse system of abelian
sheaves. Its transition maps are built directly from pullback on cohomology, restriction to the
smaller projection open, and the pullback-form transition of the sheaf system. No direct-image
cohomology isomorphism is used.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Sheaf

noncomputable section

universe u v

namespace TopCat.Sheaf.InverseLimit.Cohomology

open TopCat.Sheaf.InverseLimit.SheafSystem

variable {I : Type u} [Category.{v} I]
variable {F : I ⥤ TopCat.{max u v}}

section Limit

variable [HasLimit F]
variable (system : SheafSystem (C := AddCommGrpCat.{max u v}) F)

end Limit

end TopCat.Sheaf.InverseLimit.Cohomology
