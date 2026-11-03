/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Regular.GRing

@[expose] public section

/-!
# Essentially Finite Type Extensions of G-Rings

@stack 07PV
@stack 07PX

This leaf owns the cross-universe permanence API for G-rings.  The results are
explicit theorems rather than global instances because the algebra base cannot
be recovered canonically from the target ring.
-/

universe u v

namespace IsGRing

end IsGRing
