/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Group
public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.BivariantClass.FlatPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Bivariant class imports for smooth morphisms

This module brings together the bivariant group, composition, and flat
pullback interfaces with Mathlib's theory of smooth morphisms. The flat
pullback import includes compatibility with proper pushforward on cycles
and with Gysin homomorphisms for zero schemes on Chow groups.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
