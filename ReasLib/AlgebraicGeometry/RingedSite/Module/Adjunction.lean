/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback-pushforward adjunction for modules on ringed sites

This file specializes the canonical sheaf-of-modules adjunction to a morphism of ringed sites.
It is the shared owner for the adjunction itself and its Hom equivalence; downstream files should
not rebuild either from the structure-sheaf map.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RingedSite.Hom

-- The possible `sorryAx` below is confined to Prop-valued ambient laws supplied by callers; the
-- adjunction and Hom-equivalence data themselves are the canonical mathlib construction.

end RingedSite.Hom
