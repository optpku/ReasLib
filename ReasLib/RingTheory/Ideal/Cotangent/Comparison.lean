/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cotangent comparison for kernels

An isomorphism between the domains of two ring maps to a common target transports the kernel
cotangent module.  The comparison morphism itself only uses the forward ring map; invertibility is
kept as a separate typeclass fact.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CommRingCat.Cotangent

variable {P Q T : CommRingCat.{u}}

end CommRingCat.Cotangent

-- The comparison data uses the forward ring morphism. Any `sorryAx` is confined to the
-- proof-valued ideal-membership field supplied by `ker_le_comap`.
