/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Underlying
public import ReasLib.AlgebraicGeometry.RingedSite.Module.BaseChange
public import ReasLib.CategoryTheory.Sites.BeckChevalley
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module base change from squares of sites

The site-level Beck--Chevalley map is not automatically a morphism of module sheaves.  This leaf
records the missing mathematical datum explicitly: a square of module pullbacks together with the
statement that its mate becomes the site-level comparison after forgetting module structure.
Finality can then be transferred through the conservative forgetful functor.

This separation prevents a merely commutative square of underlying site functors from being used as
if it also contained the necessary compatibility of the four structure-ring maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w z

namespace RingedSite.Hom.FinalSquare

section Definition

end Definition

namespace ModuleLift

section LowerShriek

end LowerShriek

end ModuleLift

end RingedSite.Hom.FinalSquare
