/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Gorenstein.Ring

/-!
# Krull dimension and Gorenstein rings

This module re-exports the basic theory of Krull dimension and the definition of
a Gorenstein ring. For a Noetherian ring, the latter property is expressed in
terms of its localizations at prime ideals.
-/

@[expose] public section

universe u

open CategoryTheory

namespace IsGorensteinRing

end IsGorensteinRing
