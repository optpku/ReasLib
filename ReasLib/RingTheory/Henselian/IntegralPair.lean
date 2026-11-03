/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral extensions of henselian pairs

Henselianity of a pair is preserved when its ideal is extended along an integral algebra map.
The mapped ideal keeps the source algebra and ideal visible in the class head, so this transfer is
available as a named instance without introducing a separate pair predicate.

@stack 09XK
-/

@[expose] public section

universe u v

-- Proof strategy: use the Gabber root/idempotent-lifting criterion for both pairs, descend a
-- finite target configuration to a finite integral `A`-subalgebra, apply henselianity of
-- `(A, I)`, and transport bijectivity through the quotient and scalar-extension maps.
