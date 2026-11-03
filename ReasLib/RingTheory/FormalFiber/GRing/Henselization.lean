/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.GRing
public import ReasLib.RingTheory.FormalFiber.PRing.Henselization

@[expose] public section

/-!
# G-rings under Henselization

@stack 07QR

These theorems specialize the reusable `P`-ring permanence API to geometrically regular formal
fibers.  The source ring is not determined by the target ring alone, so the source `G`-ring fact
remains an explicit argument instead of becoming a hidden-base instance.
-/

universe u

namespace IsHenselizationOf

end IsHenselizationOf

namespace IsStrictHenselizationOf

end IsStrictHenselizationOf
