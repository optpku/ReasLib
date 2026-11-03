/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GlobalDimension.IdealQuotient
public import ReasLib.RingTheory.GlobalDimension.Localization

/-!
# Detecting global dimension on localizations

For a commutative Noetherian ring, a fixed global-dimension bound can be checked after
localization at every maximal or prime ideal. Taking an existential uniform bound gives the
corresponding criteria for finite global dimension.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HasGlobalDimensionLE

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end HasGlobalDimensionLE

namespace IsFiniteGlobalDimensionRing

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

end IsFiniteGlobalDimensionRing
