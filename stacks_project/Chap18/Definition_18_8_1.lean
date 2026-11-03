/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary
import StacksCheckRecall

@[expose] public section

/-!
# Definition 18.8.1

Compatibility facade for the presentation-independent structure-sheaf `2`-morphism API.
-/

open CategoryTheory

universe uX vX uY vY uZ vZ w

namespace RingedSite.ToposHom

/- Definition 18.8.1: a `2`-morphism between arbitrary ringed-topos morphisms is a
direct-image transformation whose canonical lift to ring-valued sheaves is compatible with the
two structure-sheaf maps. -/

/- Vertical composition is supplied by the same reusable owner API. -/

section HorizontalComposition

/- Horizontal composition works across a third site with independent site universes. -/

end HorizontalComposition

end RingedSite.ToposHom
