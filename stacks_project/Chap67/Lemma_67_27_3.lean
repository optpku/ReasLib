/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiFinite.Composition
import StacksCheckRecall

/-!
# Composition of quasi-finite morphisms of algebraic spaces

The composition of a pair of quasi-finite morphisms of algebraic spaces is
quasi-finite, and the same holds for morphisms that are locally quasi-finite
in the Stacks sense (locally of finite type and locally quasi-finite).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.27.3 (1): The composition of quasi-finite morphisms of algebraic
spaces is quasi-finite. -/

/- Lemma 67.27.3 (2): The composition of locally quasi-finite morphisms of
algebraic spaces is locally quasi-finite. -/

end AlgebraicGeometry.AlgebraicSpace
