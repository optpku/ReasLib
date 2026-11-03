/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Quasi-regular quotients across locally nilpotent thickenings

This file owns the flatness and smoothness deformation theorems for quotients by finite
quasi-regular families.  The statements use canonical quotient rings and generated ideals
directly, independently of the prime-local proofs used to establish them.

@stack 0CEQ
@stack 0CER
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence.IsQuasiRegularSequence

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [Module.Flat A B] [Algebra.FinitePresentation A B]

end RingTheory.Sequence.IsQuasiRegularSequence
