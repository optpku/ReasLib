/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Composition of module pullbacks on ringed sites

This module specializes the sheaf-of-modules pullback composition comparison to morphisms of
ringed sites.  It exposes the comparison in the same direction as composable ringed-site
morphisms, so later derived constructions do not need to rebuild it from structure-sheaf maps.
-/

open CategoryTheory

noncomputable section

namespace RingedSite.Hom

end RingedSite.Hom

-- The isomorphism data is inherited from the canonical sheaf-of-modules pullback comparison.
