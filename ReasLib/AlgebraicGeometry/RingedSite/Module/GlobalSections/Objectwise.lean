/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Objectwise sections and direct image on ringed sites

This leaf owns the underived section-ring map, restriction of scalars, and the natural
isomorphism identifying sections on a preimage object with sections after direct image.  Derived
comparison files build on this owner rather than recreating the underived map.
-/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory Opposite

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

namespace ModuleSections

end ModuleSections

end RingedSite.Hom
