/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.Algebra.Module.IdealPower.Quotient.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation of completed linear maps

A point in the adic completion of `Hom_R(M, N)` evaluates on a completed point of `M` by
evaluating at every ideal-power quotient stage and lifting the compatible values to the
completion of `N`.  This file owns that canonical map without Noetherian or finiteness
hypotheses; those hypotheses enter only when proving that the map is an isomorphism.
@stack 09BB
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace Ideal.PowerQuotient.Hom

variable {R : Type u} [CommRing R]

/-- The quotient-valued evaluation family associated to a completed linear map. -/
@[stacks 09BB "quotient evaluation family of a completed linear map"]
noncomputable def completedEvaluationFamily
    (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M]
    (N : Type w) [AddCommGroup N] [Module R N]
    (z : AdicCompletion I (M →ₗ[R] N)) :
    (n : ℕ) → AdicCompletion I M →ₗ[R] Ideal.PowerQuotient I N n
  | 0 => 0
  | n + 1 =>
      (exactQuotientComparison I M N ⟨n + 1, Nat.succ_pos n⟩
        (AdicCompletion.eval I (M →ₗ[R] N) (n + 1) z)).comp
          (AdicCompletion.eval I M (n + 1))

end Ideal.PowerQuotient.Hom
