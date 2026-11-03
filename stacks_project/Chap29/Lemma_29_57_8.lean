/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDegree.Etale

open AlgebraicGeometry
open CategoryTheory Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 29.57.8: for an étale morphism `f : X ⟶ Y` and a natural number `n`, the following
are equivalent: `n` bounds the degrees of the fibres of `f`; every field-valued base change
`Spec(k) ×[Y] X` has at most `n` points; and after base change to every separable algebraic
closure of every residue field `κ(y)`, the resulting fibre has at most `n` points. -/

