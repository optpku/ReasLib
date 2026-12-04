/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber

/-!
# Special fibres and finite greatest common divisors

This module re-exports the ideal sheaf of the closed fibre over a local base and
the description of its reduced irreducible components by ideal sheaves on the
total space. It also exposes greatest common divisors and least common multiples
of finite families, the arithmetic operations used with component multiplicities.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
