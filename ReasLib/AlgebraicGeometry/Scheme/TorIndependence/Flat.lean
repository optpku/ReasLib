/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence

/-!
# Flat morphisms and Tor independence

This module collects the interfaces for flat morphisms and Tor independence of
schemes over a common base. Flatness is tested on stalk maps, and Tor independence
compares the two source stalks over the base stalk at their common image.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.TorIndependentOver

end AlgebraicGeometry.Scheme.TorIndependentOver
