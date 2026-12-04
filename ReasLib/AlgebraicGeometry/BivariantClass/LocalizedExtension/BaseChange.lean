/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.LocalizedExtension

/-!
# Restriction and closed covers for localized extensions

This module re-exports the localized extension interface. It brings together
bivariant restriction and the signed Chow pushforward complex for a cover by
two closed subschemes, which furnish the restriction and gluing data used
in the base-change setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.IsLocalizedExtension

end AlgebraicGeometry.BivariantClass.IsLocalizedExtension
