/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.RingTheory.Kaehler.JacobiZariski
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Kähler transitivity short complex

For a tower of commutative algebras `R → S → T`, the canonical maps

`T ⊗[S] Ω[S⁄R] ⟶ Ω[T⁄R] ⟶ Ω[T⁄S]`

form the transitivity short complex.  The underlying maps and the categorical
packaging live here; exactness and short-exactness are separate statements so
that downstream users can consume the smallest useful API.

The `ModuleCat` packaging uses one universe for `R`, `S`, and `T`.  The map
theorems in `ReasLib.RingTheory.Kaehler.JacobiZariski` remain universe-polymorphic;
this uniformity is only the unavoidable boundary imposed by `ModuleCat`.

@stack 04B2
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace KaehlerDifferential.Transitivity

variable {R S T : Type u}
variable [CommRing R] [CommRing S] [CommRing T]
variable [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

end KaehlerDifferential.Transitivity
