/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Resolution
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.Normal.Local

/-!
# Resolution and complete local rings

This module re-exports scheme resolutions, defined as modifications with regular source over
Noetherian integral schemes. It also re-exports Krull dimension and the local ring notions of
normality and completeness with respect to the maximal ideal.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
