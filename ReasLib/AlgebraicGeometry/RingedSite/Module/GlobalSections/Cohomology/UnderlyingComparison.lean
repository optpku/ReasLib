/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.UnderlyingComparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology after forgetting module scalars

This file owns the cohomology-group consequences of the derived comparison between module global
sections and global sections of the underlying additive sheaf.  The localized statement combines
the global comparison on the slice site with the canonical restriction to that slice.
@stack 091E
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Abelian.Ext

noncomputable section

universe u v

variable {C : Type u} [Category.{max u v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable [HasSheafify J AddCommGrpCat.{max u v}]
variable [HasExt (Sheaf J AddCommGrpCat.{max u v})]
variable {R : Sheaf J RingCat.{max u v}}

namespace SheafOfModules.Cohomology

/-!
The following two declarations are source-facing degree-one views.  The all-degree comparison
above is the reusable core, while these views keep the two textbook orientations visible without
choosing an inverse from a proposition.  The actual derived natural-isomorphism data lives in
`RingedSite.Hom.ModuleSections.globalIso`.
-/

end SheafOfModules.Cohomology
