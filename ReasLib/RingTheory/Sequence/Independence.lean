/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.RingHom.Flat

public section

universe u

namespace RingTheory.Sequence

variable {A : Type u} [CommRing A]

/-- A finite family in a ring is independent when its canonical classes are linearly independent
over the quotient ring in the cotangent module of the ideal that it generates. -/
def IsIndependent {n : ℕ} (f : Fin n → A) : Prop :=
  let I := Ideal.span (Set.range f)
  LinearIndependent (A ⧸ I)
    (fun i ↦ I.toCotangent ⟨f i, Ideal.subset_span (Set.mem_range_self i)⟩)

namespace IsIndependent

universe v

end IsIndependent

end RingTheory.Sequence
