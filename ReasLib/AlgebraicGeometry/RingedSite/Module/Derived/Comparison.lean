/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction

/-!
# Derived functor comparisons on ringed sites

This module re-exports the setting for the adjunction between derived pullback and derived
pushforward of module sheaves. The adjunction uses the total left-derived pullback and total
right-derived pushforward, with universal properties for their composites as hypotheses.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite.Hom

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

end RingedSite.Hom
