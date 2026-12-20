/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.FittingIdeal.Presentation
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Intrinsic Fitting Ideals

@stack 07Z9

This module defines the intrinsic Fitting ideals of finite modules from the
presentation-level construction and records their primary comparison API.
-/

universe u v w

section

variable (R : Type u) [CommRing R]

/-- The convention for the Fitting ideal in index `-1`: it is the zero ideal. -/
@[stacks 07Z9 "negative-one Fitting ideal"]
abbrev fittingIdealNegOne : Ideal R :=
  (⊥ : Ideal R)

end

section

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

/-- A surjective presentation of `M` by a finite coordinate free module.
This type is allowed to be empty when `M` is not finite. -/
@[stacks 07Z9 "surjective finite free presentation of a module"]
abbrev SurjectivePresentation :=
  Σ n : ℕ, { π : (Fin n → R) →ₗ[R] M // Function.Surjective π }

/- The empty-presentation convention makes the data owner total: if `M` has no
finite free surjection, the infimum below is `⊤`. All mathematical comparison
theorems retain the finiteness hypotheses under which the usual Fitting ideal
is recovered. -/

/-- The `k`th intrinsic Fitting ideal of an `R`-module, computed as the infimum
of the ideals attached to all its surjective finite free presentations. -/
@[stacks 07Z9 "intrinsic Fitting ideal"]
def fittingIdeal : ℕ → Ideal R := fun k ↦
  sInf <| Set.range fun P : SurjectivePresentation R M ↦ presentationFittingIdeal R M k P.2.1

namespace FittingIdeal

/-! Textbook notation for intrinsic Fitting ideals. -/
scoped notation "Fit[" R "]_(" k ")(" M ")" => fittingIdeal R M k

end FittingIdeal

open scoped FittingIdeal

/-- The Fitting ideal one step below `Fit_r(M)`, with the convention
`Fit_{-1}(M) = 0`. -/
@[stacks 07Z9 "preceding Fitting ideal"]
abbrev precedingFittingIdeal (r : ℕ) : Ideal R :=
  if r = 0 then fittingIdealNegOne R else Fit[R]_(r - 1)(M)

end
