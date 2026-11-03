/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Maximal ideals in integral algebras over local rings

The contraction of a maximal ideal along an integral algebra map is the
maximal ideal of the local base.  The named theorem and its canonical
`LiesOver` instance are shared by integral closures and arbitrary integral
algebras alike.

@stack 09EA
-/

universe u v

namespace Ideal

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
variable [Algebra.IsIntegral R S]

-- Proof strategy: apply `Ideal.isMaximal_comap_of_isIntegral_of_isMaximal` to show that
-- `m.under R` is maximal, then identify it with the unique maximal ideal of the local ring `R`
-- using `IsLocalRing.eq_maximalIdeal`, with the equality oriented as stated.

-- Proof strategy: construct `Ideal.LiesOver` from `IsMaximal.under_eq_maximalIdeal m`; the
-- instance contains no additional choice beyond this contraction equality.

end Ideal
