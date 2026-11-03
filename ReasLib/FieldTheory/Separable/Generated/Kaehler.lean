/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Separable.FormallySmooth
public import ReasLib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kähler criteria for Stacks-separable field extensions

This leaf turns the field-level formal-smoothness criterion for
`Algebra.IsSeparableOver` into reusable Jacobi-Zariski consequences.

@stack 031X
@stack 0322
-/

@[expose] public section

universe u v w

namespace Algebra.IsSeparableOver

variable {R : Type u} {k : Type v} {K : Type w}
variable [CommRing R] [Field k] [Field K]
variable [Algebra R k] [Algebra R K] [Algebra k K] [IsScalarTower R k K]

end Algebra.IsSeparableOver
