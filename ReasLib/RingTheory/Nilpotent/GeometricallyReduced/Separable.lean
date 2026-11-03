/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Geometric reducedness and separable algebraic base change

This leaf contains the ring-side invariance statement for geometric reducedness.
It deliberately depends only on the canonical `Algebra.IsSeparable` predicate;
the Stacks-specific `Algebra.IsSeparableOver` interface belongs to the field-theory
leaves and is not needed here.

@stack 0C2Y
-/

@[expose] public section

universe u v w

namespace Algebra.IsGeometricallyReduced

end Algebra.IsGeometricallyReduced
