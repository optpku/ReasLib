/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import ReasLib.CategoryTheory.Sites.Cech.Cofinal.Finite
public import ReasLib.CategoryTheory.Sites.Cofiltered.StageFamily.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of cofiltered stage families

This leaf owns the fixed-object cohomology diagrams attached to a compatible family on a
cofiltered site diagram.  The coefficient universe is pinned to the common site universe because
Mathlib's representable `cohomologyPresheafFunctor` uses the site's morphism universe; the output
Ext universe remains polymorphic.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.CofilteredSiteDiagram
open CategoryTheory.Sheaf

noncomputable section

universe z u

namespace CategoryTheory.CofilteredSiteDiagram.StageFamily.Cohomology

variable (S : CofilteredSiteDiagram.{u, u, u})

section Comparison

variable [∀ i : S.I, HasWeakSheafify (S.stageTopology i) AddCommGrpCat.{u}]
variable [∀ i : S.I, HasSheafify (S.stageTopology i) AddCommGrpCat.{u}]
variable [∀ i : S.I, HasExt.{z} (Sheaf (S.stageTopology i) AddCommGrpCat.{u})]

variable [∀ {i j : S.I} (a : j ⟶ i),
  ∀ G : (S.stage i)ᵒᵖ ⥤ AddCommGrpCat.{u},
    (S.stageFunctor a).op.HasLeftKanExtension G]

end Comparison

end CategoryTheory.CofilteredSiteDiagram.StageFamily.Cohomology

end
