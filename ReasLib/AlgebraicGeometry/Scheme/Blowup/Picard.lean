/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.TwistingSheaf

/-!
# Picard groups of blowups

This module collects the Picard group of a scheme and the twisting sheaves
associated to the exceptional ideal of a blowup. It also re-exports regular
local rings for studying line bundles on blowups over a regular local base.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
