/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import stacks_project.Chap94.Definition_94_12_1_AlgebraicStack
public import stacks_project.Chap100.Lemma_100_7_1_SmoothLocal

/-!
# Locally Noetherian algebraic stacks

An algebraic stack is locally Noetherian when it admits a surjective smooth
atlas from a locally Noetherian scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- An algebraic stack is locally Noetherian if it admits a surjective smooth
atlas from a locally Noetherian scheme. -/

/- There is a surjective smooth atlas from a locally Noetherian scheme. -/

namespace IsLocallyNoetherian

/- A locally Noetherian algebraic stack admits a surjective smooth atlas from a
locally Noetherian scheme. -/

/- A surjective smooth atlas from a locally Noetherian scheme witnesses that
the algebraic stack is locally Noetherian. -/

end IsLocallyNoetherian

/- An algebraic stack is locally Noetherian if and only if it admits a
surjective smooth atlas from a locally Noetherian scheme. -/

/- The canonical slice of a locally Noetherian scheme over `S` is a locally
Noetherian algebraic stack. -/

/- An algebraic stack is locally Noetherian if and only if it admits a
surjective smooth scheme atlas whose source is locally Noetherian. -/

end AlgebraicGeometry.AlgebraicStack
