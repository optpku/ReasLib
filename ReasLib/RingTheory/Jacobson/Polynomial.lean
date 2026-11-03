/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Jacobson.Idempotent
public import ReasLib.RingTheory.ReesAlgebra.Integral.Idempotent
public import Mathlib.RingTheory.Ideal.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Polynomial witnesses over Jacobson ideals

@stack 0EM0

A product decomposition of the closed fiber of a finite algebra yields a monic polynomial
relation with a prescribed reduction over a Zariski pair.
-/

@[expose] public section

open Polynomial

universe u v w w'

namespace Algebra

variable {A : Type u} {B : Type v} {B₁ : Type w} {B₂ : Type w'}
variable [CommRing A] [CommRing B] [CommRing B₁] [CommRing B₂]
variable [Algebra A B] [Module.Finite A B]
variable (I : Ideal A)
variable [Algebra (A ⧸ I) B₁] [Algebra (A ⧸ I) B₂]

end Algebra
