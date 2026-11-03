/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal.Components.Noetherian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

section

variable (X : Scheme.{u}) [IsNoetherian X]

/- Lemma 28.7.6: a Noetherian scheme `X` is normal if and only if `X` is a finite disjoint union
of normal integral schemes, expressed as a finite pairwise disjoint open cover by open subschemes
that are both integral and normal. -/

end
