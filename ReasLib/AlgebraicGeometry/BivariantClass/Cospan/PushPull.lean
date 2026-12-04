/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import ReasLib.AlgebraicGeometry.BivariantClass.Cospan.ProperPushforward

/-!
# Pushforward and pullback for bivariant cospans

This module re-exports the proper pushforward and flat pullback modules for
bivariant classes. These imports provide comparison maps between displayed
pullbacks of the two legs of a cospan, as well as the cycle-level
base-change and composition formulas for flat pullback and its interaction
with Gysin operations on Chow groups.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cospan

end AlgebraicGeometry.BivariantClass.Cospan
