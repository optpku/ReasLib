/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Integral.Decomposition
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)

/- Lemma 33.9.2: a scheme over a field is geometrically integral if and only if
it is both geometrically reduced and geometrically irreducible. -/

