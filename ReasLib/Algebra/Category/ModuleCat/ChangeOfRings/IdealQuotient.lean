/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Coextension of scalars along an ideal quotient

Coextension from a commutative ring to its quotient by an ideal is naturally isomorphic to the
functor of elements annihilated by that ideal.
-/

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.ModuleCat.IdealTorsion

variable {A : Type u} [CommRing A]

end CategoryTheory.ModuleCat.IdealTorsion
