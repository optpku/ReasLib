/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import ReasLib.RingTheory.RingHom.PowerGeneration
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.46.5

@stack 0545
-/

/-!
# Lemma 10.46.5

The four-generator statement is specific to the polynomial ring `ℤ[x, y]`, so it remains a
source-facing corollary rather than a ReasLib owner.  Its proof-only binomial and valuation
calculations are intentionally not exported.  The reusable closure principle used by that
calculation is `RingHom.PowerGeneration.add_mem_of_nonnegative`.
-/

namespace MvPolynomial
namespace MixedPower

local notation "Pxy" => MvPolynomial (Fin 2) ℤ
local notation "x" => (X (0 : Fin 2) : Pxy)
local notation "y" => (X (1 : Fin 2) : Pxy)

variable (p n m : ℕ)

local notation "mixedPowerMultipleSubalgebra" =>
  Algebra.adjoin ℤ
    ({x ^ (p ^ n), p ^ n • x, y ^ (p ^ m), p ^ m • y} : Set Pxy)

end MixedPower
end MvPolynomial

/- The generic positive-witness closure used by the source-specific statement. -/

