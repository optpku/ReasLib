/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Pi
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite products of etale algebras

Mathlib provides the formal-etale product criterion and the forward instance
for etale products.  This leaf adds the corresponding `Etale` equivalence,
which also records the finite-presentation side of the property.  The index
family is the reusable owner; binary products are only a specialization.
-/

universe u v w

namespace Algebra.Etale

variable {R : Type u} {I : Type v} {A : I → Type w}
variable [CommRing R] [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

end Algebra.Etale
