/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension.Pushforward
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover

/-!
# Proper pushforward for localized extensions on closed covers

This module re-exports the closed-cover setting for localized Chern classes with the
imports for proper pushforward of localized bivariant extensions. These bring together
proper pushforward of bivariant classes, vanishing, and the properness of closed
immersions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

end AlgebraicGeometry.LocalizedChern
