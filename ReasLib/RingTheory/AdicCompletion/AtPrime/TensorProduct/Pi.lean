/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime.TensorProduct

@[expose] public section

/-!
# Products of completed local factors

@stack 07N9

For an algebra `R → S` and a prime `p` of `R`, this leaf owns the canonical
map from the tensor product with the completed local ring at `p` to the
product of the completed local rings at the primes of `S` over `p`.  Its
bijectivity is stated separately under the finite Noetherian hypotheses, so
applications can use coordinate formulas without committing to a chosen
inverse equivalence.
-/

open IsLocalRing
open scoped TensorProduct

universe u v

namespace AdicCompletion.AtPrime.TensorProduct.Pi

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

end AdicCompletion.AtPrime.TensorProduct.Pi
