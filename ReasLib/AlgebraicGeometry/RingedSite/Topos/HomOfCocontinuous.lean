/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Hom
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous

/-!
# Cocontinuous site functors and morphisms of ringed topoi

This module re-exports sheaf pullback and the induced geometric morphism for a cocontinuous
site functor. It also exposes the interface for morphisms of ringed topoi, which equips a
geometric morphism with a map from the inverse image of the target structure sheaf to the
source structure sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MorphismOfTopoiIn

universe uX vX uY vY w

namespace RingedSite.Cocontinuous

end RingedSite.Cocontinuous
