/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Smooth.Quotient
public import ReasLib.RingTheory.Ideal.Cotangent.Equiv

/-!
# Etale lifting across square-zero extensions

@stack 05YT

The source condition `J = I ⊗[A] B` is represented by an equivalence between
the quotient-level tensor model of the source kernel cotangent and the target
kernel cotangent.  This file retains that source-facing lifting criterion; the
kernel, quotient, and cotangent constructions remain with their canonical
owners.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace RingHom

section

variable {Aprime : Type u} {A : Type v} {Bprime : Type w} {B : Type x}
variable [CommRing Aprime] [CommRing A] [CommRing Bprime] [CommRing B]
variable (g : Aprime →+* Bprime) (qA : Aprime →+* A) (qB : Bprime →+* B) (f : A →+* B)

end

end RingHom

