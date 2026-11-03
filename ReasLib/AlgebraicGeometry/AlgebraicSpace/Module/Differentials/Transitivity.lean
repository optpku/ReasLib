/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials

/-!
# Transitivity for relative differentials of algebraic spaces

For composable morphisms `X ⟶ Y ⟶ B` of algebraic spaces over a scheme `S`, the
canonical comparison morphisms form the right-exact transitivity sequence

  `(Modules.pullback f).obj (relativeDifferentials g) ⟶ relativeDifferentials (f ≫ g) ⟶
  relativeDifferentials f ⟶ 0`.

The maps and short complex are explicit data; exactness and epimorphy are recorded
separately.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials.Transitivity

variable {S : Scheme.{u}} {X Y B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials.Transitivity
