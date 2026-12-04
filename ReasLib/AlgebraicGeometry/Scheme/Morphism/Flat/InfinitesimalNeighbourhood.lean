/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.InfinitesimalNeighbourhood
public import ReasLib.RingTheory.Flatness.QuotientPowers.LocalCriterion

/-!
# Flatness and infinitesimal neighbourhoods

This module re-exports Noetherian scheme theory and pointwise flatness for scheme morphisms.
It also brings together the construction of infinitesimal neighbourhoods of immersions
via powers of their defining ideal sheaves and local flatness criteria based on
quotients by ideal powers.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom.InfinitesimalNeighbourhood

end AlgebraicGeometry.Scheme.Hom.InfinitesimalNeighbourhood
