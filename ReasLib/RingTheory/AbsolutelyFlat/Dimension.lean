/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.AbsolutelyFlat
public import ReasLib.RingTheory.WeakDimension
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Dimension-theoretic characterizations of absolutely flat rings

This file gathers the reusable characterizations of absolute flatness by weak dimension, reduced
Krull dimension zero, and fields at prime localizations.

@stack 092F
-/

@[expose] public section

open CategoryTheory

universe u

namespace IsAbsolutelyFlatRing

variable (R : Type u) [CommRing R]

end IsAbsolutelyFlatRing
