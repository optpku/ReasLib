/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.KernelAnnihilation
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Topos
public import ReasLib.CategoryTheory.Sites.Topos.ClosedImmersion.Exactness
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules under a closed immersion of ringed topoi

The underlying morphism of topoi is assumed to be a closed immersion, while the structure-sheaf
map is separately assumed to be epic. The resulting module API is attached to the canonical
`RingedSite.Hom.modulePushforward` functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom.ModulePushforward

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vX, z}]

end RingedSite.Hom.ModulePushforward
