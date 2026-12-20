/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Symbolic powers of prime ideals

The `n`th symbolic power of a prime ideal is the contraction of its `n`th
ordinary power from the localization at that prime.  This file owns the
definition together with its quotient-kernel, primary, and radical APIs.

The exponent is allowed to be zero: the zeroth symbolic power is `⊤`.

@stack 0313
@stack 0BC0
-/

@[expose] public section

universe u v

namespace Ideal

open Localization Localization.AtPrime

variable {R : Type u} [CommRing R]
variable (𝔭 : Ideal R) [𝔭.IsPrime]

/-- For a prime ideal `𝔭` of `R`, its `n`th symbolic power is the contraction
of the `n`th power of its extension to `Localization.AtPrime 𝔭`. -/
@[stacks 0313 "symbolic power of a prime ideal"]
def symbolicPower (n : ℕ) : Ideal R :=
  comap (algebraMap R (Localization.AtPrime 𝔭))
    (map (algebraMap R (Localization.AtPrime 𝔭)) 𝔭 ^ n)

/- Proof strategy: unfold `symbolicPower`, rewrite `pow_zero`, and simplify the
comap of the top ideal. -/

/- Proof strategy: unfold `symbolicPower`, express both kernels as ideal
comaps, and use `Ideal.mk_ker` for the quotient map. -/

/- Proof strategy: identify the extended prime with the localization's maximal
ideal, show its positive power has maximal radical, and comap the resulting
primary ideal along the localization map. -/

/- Proof strategy: commute radical with comap, reduce the positive power to the
localized maximal ideal, and use `Localization.AtPrime.under_maximalIdeal`. -/

section FlatBaseChange

variable {S : Type v} [CommRing S] [Algebra R S] [Module.Flat R S]

end FlatBaseChange

end Ideal
