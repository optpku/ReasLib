/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.Transitivity.Derived
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Pretriangulated DerivedCategory

universe u

/- Lemma 37.13.11: for composable scheme morphisms `f : X ⟶ Y` and `g : Y ⟶ Z`,
with `f` locally a complete intersection, the canonical naive-cotangent transitivity triangle
is distinguished in `D(𝒪_X)`. -/

/- The canonical triangle underlying the distinguishedness statement. -/

/- Its six-term homology segment is canonically identified with the naive-cotangent
transitivity sequence. -/

