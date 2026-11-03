/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.Henselian.IntegralClosure

/-!
@stack 092X
-/

@[expose] public section

open IsLocalRing

universe u v

/- Lemma 15.105.23 (1): the domain target of an integral homomorphism from a
henselian local ring is henselian local. -/

/- Lemma 15.105.23 (2): under the same hypotheses, the homomorphism `f` is
local. -/

/- Lemma 15.105.23 (3): the domain target of an integral homomorphism from a
strictly henselian local ring is strictly henselian local. -/

/- Lemma 15.105.23 (4): under the common integral-domain hypotheses, the
induced residue-field extension is purely inseparable when `A` is strictly
henselian. -/
-- This is the one justified source-level instance pin: the base ring is fixed
-- by `f`, but cannot be recovered from an instance head on `B`, so the general
-- transfer theorem must not be registered globally.

