/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.ClosedCover

/-!
# Bivariant restriction and closed covers

This module collects the restriction interface for bivariant classes and
the Chow group complex for a cover by two closed subschemes. The complex
uses proper pushforward from the intersection to the two pieces with
opposite signs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

namespace IsLocalizedExtension

end IsLocalizedExtension

end AlgebraicGeometry.BivariantClass
