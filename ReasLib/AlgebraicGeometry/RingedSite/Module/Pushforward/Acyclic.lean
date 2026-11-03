/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.Sites.Cohomology.Acyclic

/-!
# Acyclicity and module pushforward

This file owns the reusable acyclicity properties of module pushforward along a
morphism of ringed sites.
-/

@[expose] public section

open CategoryTheory

noncomputable section

-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

universe uX vX uY vY w z

namespace RingedSite.Hom.modulePushforward

section Injective

end Injective

section TotallyAcyclic

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end TotallyAcyclic

end RingedSite.Hom.modulePushforward
