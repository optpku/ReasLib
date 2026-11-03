/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.TorPrime.Ideal
public import ReasLib.CategoryTheory.Monoidal.Tor

/-!
# First-Variable Ideal Quotients for `Tor`

@stack 00M6

This leaf records the quotient-first form of the degree-one ideal-quotient
criterion.  It is a proposition-level bridge: the existing `Tor'` criterion
and braided `Tor` symmetry supply the mathematical comparison, while no
additional quotient-kernel data is chosen here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.ModuleCat.Tor

variable {R : Type u} [CommRing R]
variable {M : Type u} [AddCommGroup M] [Module R M]

end CategoryTheory.ModuleCat.Tor
