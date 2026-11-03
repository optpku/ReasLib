/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.Topos.InternalModule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules on site-presented ringed topoi

This file defines inverse and direct image for modules along an arbitrary morphism of
site-presented ringed topoi.  The geometric stages use the presentation-independent module
functors attached to the underlying morphism of topoi.  The remaining stages are ordinary
extension or restriction of scalars along the inverse- or direct-image structure map.

The module universe is currently the same universe `w` as the structure sheaves, matching the
available equivalence between sheaves of modules and internal module objects.

Only the scalar-extension adjunction is exposed here. The full pullback--pushforward
adjunction is constructed in the companion `Topos.ModuleAdjunction` module from the
coefficient-varying lift of the underlying topos adjunction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uX vX uY vY uZ vZ w

namespace RingedSite.ToposHom

namespace ModulePullback

end ModulePullback

namespace ModulePushforward

end ModulePushforward

end RingedSite.ToposHom
