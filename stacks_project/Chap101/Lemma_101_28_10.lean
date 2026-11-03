/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Gerbe.Fppf
import StacksCheckRecall

/-!
# Gerbes have fppf inertia, diagonal, and Isom comparisons

If `f : X ⟶ Y` makes `X` a gerbe over `Y`, then the relative inertia morphism
is flat and locally of finite presentation, and the relative 2-diagonal,
fibre-product comparisons, and Isom comparisons are surjective, flat, and
locally of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.28.10 (1): the relative inertia projection is flat and locally of finite presentation.
-/

/- Lemma 101.28.10 (2): the relative 2-diagonal is surjective, flat, and locally of finite presentation.
-/

/- Lemma 101.28.10 (3): the two-fibre-product comparison is surjective, flat, and locally of finite presentation.
-/

/- Lemma 101.28.10 (4): the Isom comparison is surjective, flat, and locally of finite presentation.
-/

end AlgebraicGeometry.AlgebraicStack
