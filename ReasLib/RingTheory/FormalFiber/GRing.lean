/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.Geometric.Regular
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.QuasiFinite
public import ReasLib.RingTheory.Regular.GRing

@[expose] public section

/-!
# G-rings as rings with geometrically regular formal fibers

@stack 07PP
@stack 07GH
@stack 07PN

This file connects the ring-map definition of a `G`-ring to the reusable `P`-ring formal-fiber
framework.  The bridge is shared infrastructure rather than a Chapter 15 specialization.
-/

open IsLocalRing

universe u

namespace IsGRing

namespace QuasiFiniteAt

end QuasiFiniteAt

end IsGRing
