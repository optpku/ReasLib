/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normal.Ring
public import ReasLib.RingTheory.Normalization.Basic

@[expose] public section

/-!
# One-Dimensional Local Normalizations

This module contains normalization facts whose natural hypotheses are a reduced Nagata
one-dimensional local ring.
-/

universe u

open scoped nonZeroDivisors

namespace Normalization

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [NagataRing R] [IsReduced R]

end

end Normalization
