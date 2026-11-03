/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.RingTheory.RingHom.Fiber.FiniteType
import StacksCheckRecall

universe u v

/- Lemma 37.31.2: for a finite-type ring map `φ : R →+* S`, if the fibers of
the polynomial evaluation map sending `X` to `a` have Krull dimension at most
`d`, then the same bound holds after sending `X` to `a ^ n + b` for every
sufficiently large `n`. -/

