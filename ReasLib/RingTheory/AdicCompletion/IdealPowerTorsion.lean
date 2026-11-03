/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.BaseChange.Bijective
public import ReasLib.RingTheory.AdicCompletion.Congruence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic completion of ideal-power torsion modules

Finite generation identifies every ideal-power quotient of a ring with the
corresponding quotient of its adic completion.  The general base-change owner
then makes the canonical tensor unit bijective on ideal-power torsion modules.

@stack 0BNK
-/

@[expose] public section

open scoped TensorProduct

universe u v

section

variable {R : Type u} [CommRing R]
variable (I : Ideal R)
variable {M : Type v} [AddCommMonoid M] [Module R M]

-- Proof strategy: use finite generation to identify the `I ^ n` quotient of the completion
-- with `R ⧸ I ^ n`, then compare the canonical quotient map with that equivalence.

-- Proof strategy: apply the generic ideal-power base-change theorem, discharging each
-- positive quotient hypothesis with `adicCompletion_quotientMap_bijective`.

end
