/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over.IrreducibleComponentMultiplicity

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

/- Lemma 62.3.1: for a field extension `K / k` and an integral locally algebraic scheme `Z`
over `k`, the multiplicity of any irreducible component of its base change to `K` is a power
of the exponential characteristic of `k`. -/

/- In characteristic zero, every irreducible component of a field-extension base change of an
integral locally algebraic scheme has multiplicity one. -/

