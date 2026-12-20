/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.AdicCompletion.Polynomial.Evaluation
public import ReasLib.Algebra.Category.CommAlgCat.TopologicallyFiniteType.BaseChange.Maps
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Same-variable completed presentations under pair base change

A map of pairs `(A1, I1) → (A2, I2)` and a completed polynomial
presentation of `B1` over `(A1, I1)` induce a same-variable presentation of the
completed base change `(B1 ⊗[A1] A2)^∧` over `(A2, I2)`, together with the
coefficient-extension map of completed polynomial rings.
-/

@[expose] public section

noncomputable section

universe u

open Algebra.NaiveCotangent.Adic
open Algebra.TopologicallyFiniteType
open CommAlgCat.TopologicallyFiniteType (includeLeftToCompletion)

variable {A1 A2 : Type u} [CommRing A1] [CommRing A2] [Algebra A1 A2]

namespace Algebra.TopologicallyFiniteType

/-- The `B`-algebra structure on `(B ⊗[A1] A2)^∧` induced by
`includeLeftToCompletion`. -/
instance instAlgebraLeft (I2 : Ideal A2) (B : Type u)
    [CommRing B] [Algebra A1 B] :
    Algebra B (completedBaseChange A1 I2 B) :=
  (includeLeftToCompletion I2 B).toAlgebra

end Algebra.TopologicallyFiniteType

namespace Algebra.NaiveCotangent.Adic

namespace Presentation

variable {B1 : Type u} [CommRing B1] [Algebra A1 B1]

end Presentation

end Algebra.NaiveCotangent.Adic
