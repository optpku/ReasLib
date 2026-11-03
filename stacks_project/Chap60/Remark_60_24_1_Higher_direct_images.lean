/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSite RingedSite.Hom
open AlgebraicGeometry.Scheme.Crystalline

noncomputable section

universe u

/- Remark 60.24.1 (Higher direct images): for a compatible morphism of
prime-local divided-power bases and a commuting square of source schemes with
locally nilpotent prime, evaluation of the crystalline derived direct image of
a module at a target thickening is the iterated crystalline structure direct
image over the divided-power pullback followed by its Zariski direct image.
The module is embedded in degree zero, and its restriction is taken on the
crystalline site of the inverse-image open. -/

