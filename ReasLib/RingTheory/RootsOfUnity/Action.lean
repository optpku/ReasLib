/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Automorphisms of roots of unity

An automorphism of a commutative monoid preserves every group of roots of unity.  This file
packages that restriction functorially as a homomorphism of automorphism groups.
@stack 0BU5
-/

universe u

namespace MulAut

variable {R : Type u} [CommMonoid R]

end MulAut
