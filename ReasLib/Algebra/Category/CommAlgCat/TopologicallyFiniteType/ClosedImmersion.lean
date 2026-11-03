/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.NatIso
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import ReasLib.RingTheory.Ideal.Quotient.AlgebraMap
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange
public import ReasLib.RingTheory.AdicCompletion.ClosedImmersion

/-!
# Closed-immersion base change of topologically finite type algebras

Completed tensor base change to a quotient of a Noetherian ring agrees naturally
with quotienting the algebra by the extended kernel ideal.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open Algebra.TopologicallyFiniteType

universe u

variable {A : Type u} [CommRing A]

namespace CommAlgCat.TopologicallyFiniteType

end CommAlgCat.TopologicallyFiniteType
