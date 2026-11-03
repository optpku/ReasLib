/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Henselian.StrictHenselian

@[expose] public section

/-!
# Ring Equivalences of Henselian Local Rings

The henselian and strictly henselian local-ring properties are intrinsic to the
underlying ring.  This leaf owns their transport along ring equivalences, including
carrier changes across universes.
-/

universe u v

namespace HenselianLocalRing

end HenselianLocalRing

namespace StrictHenselianLocalRing

end StrictHenselianLocalRing
