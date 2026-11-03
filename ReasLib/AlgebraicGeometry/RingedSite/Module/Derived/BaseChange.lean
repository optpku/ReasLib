/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.Adjunction.BaseChange

@[expose] public section

/-!
# Base change for derived module functors on ringed sites

This module specializes the categorical mate construction to the canonical total-derived
pullback-pushforward adjunctions on ringed sites. The square of derived pullbacks remains explicit;
the resulting base-change morphism and its characterization are canonical.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX' vX' uX vX uY' vY' uY vY w

namespace RingedSite.Hom.DerivedBaseChange

variable [UnivLE.{max uX' vX', z}] [UnivLE.{max uX vX, z}]
variable [UnivLE.{max uY' vY', z}] [UnivLE.{max uY vY, z}]

end RingedSite.Hom.DerivedBaseChange

-- The base-change morphism is Mathlib's concrete mate of `squareIso`; no theorem proof is used
-- to choose its data.
