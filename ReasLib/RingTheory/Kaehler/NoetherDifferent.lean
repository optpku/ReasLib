/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Kaehler.Basic

@[expose] public section

open scoped TensorProduct

universe u v

namespace KaehlerDifferential

/-- The Noether different of a commutative algebra, defined as the image under multiplication
of the annihilator of the diagonal ideal. -/
noncomputable def noetherDifferent (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] :
    Ideal B :=
  Ideal.map (Algebra.TensorProduct.lmul' A).toRingHom (ideal A B).annihilator

end KaehlerDifferential
