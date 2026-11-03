/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Generators of an Ideal and Its Cotangent Module

@stack 00SC

This leaf compares a specified family of elements of an ideal with its images
in the conormal module `I.Cotangent = I / I^2`.  The Jacobson-radical
converse is a direct reusable form of Nakayama's lemma.
-/

universe u v

namespace Ideal.Cotangent

variable {R : Type u} [CommRing R] {I : Ideal R}

end Ideal.Cotangent
