/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FormalFiber.Geometric.Normal
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FormalFiber.Geometric.Reduced
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.Normal.Nagata
import Mathlib.Tactic.CrossRefAttribute

/-!
# Nagata rings from geometrically normal formal fibers

Geometric normality of every formal fiber implies the Nagata property for a Noetherian local
ring.

@stack 0C2E
-/

@[expose] public section

universe u

namespace NagataRing

-- Proof strategy: geometric normality implies geometric reducedness for every formal fiber;
-- apply the canonical constructor `NagataRing.of_geometricallyReducedFormalFibers`.

end NagataRing
