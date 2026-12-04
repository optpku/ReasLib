/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Catenary.Basic

/-!
# Catenarity and Krull dimension

This module re-exports the basics of Krull dimension and the definitions of local and
Noetherian rings. It also re-exports `IsCatenaryRing`, which expresses catenarity of a
commutative ring through the catenarity of its prime spectrum.
-/

@[expose] public section

universe u

namespace IsCatenaryRing

end IsCatenaryRing
