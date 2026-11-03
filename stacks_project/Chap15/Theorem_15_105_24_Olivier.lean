/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.Weakly.StrictHenselian
import StacksCheckRecall

/-!
# Olivier's theorem for weakly etale local maps

This file records Theorem 15.105.24 (Olivier), Stacks `092Z`, through the shared strictly
henselian weakly etale owner.

@stack 092Z
-/

@[expose] public section

-- The epimorphism step used in Olivier's theorem.

-- Theorem 15.105.24 (Olivier): a weakly etale local homomorphism from a strictly henselian local
-- ring to a local ring is bijective.

