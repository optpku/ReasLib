/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal.FiberComponents

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 37.52.1: for a dominant locally finite-type morphism between irreducible schemes,
the support of a locally principal closed subscheme in a fibre is a union of irreducible
components when it avoids the generic fibre and the special-fibre dimension is at most the
generic-fibre dimension. -/

