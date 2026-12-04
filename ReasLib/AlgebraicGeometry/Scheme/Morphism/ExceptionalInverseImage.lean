/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward

/-!
# Scheme and derived pushforward imports for exceptional inverse images

This module re-exports schemes and the derived direct-image API for modules on
ringed spaces. The latter includes cochain-level pushforward followed by localization
to the derived category, as well as notation for derived pushforward.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace ExceptionalInverseImage

end ExceptionalInverseImage

end AlgebraicGeometry.Scheme
