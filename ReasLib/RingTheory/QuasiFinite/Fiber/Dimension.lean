/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Fiber.MinimalPrime

@[expose] public section

/-!
# Quasi-finiteness and fiber dimension

@stack 04GG

This leaf relates quasi-finiteness at points over an arbitrary base prime to
the dimensions of the irreducible components of the corresponding
residue-field fiber.  The statements do not require the base ring to be
local, so closed-fiber specializations belong in downstream applications.
-/

universe u v

namespace Algebra.QuasiFiniteAt

end Algebra.QuasiFiniteAt
