/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Completion.LocalRing

/-!
# Local algebra imports for hypersurfaces

This module re-exports ideal quotients and the definitions of regular local rings
and local rings complete with respect to their maximal ideals. It also exports
the local and primewise Cohen-Macaulay conditions for modules.
-/

@[expose] public section

universe u

namespace IsLocalRing

end IsLocalRing
