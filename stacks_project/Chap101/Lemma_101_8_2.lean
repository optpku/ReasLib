/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Immersion.Noetherian
import StacksCheckRecall

/-!
# Immersions into (locally) Noetherian algebraic stacks

An immersion of algebraic stacks into a locally Noetherian algebraic stack has
locally Noetherian source and is quasi-compact. If the target is Noetherian,
the source is Noetherian.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.8.2 (1): an immersion of algebraic stacks into a locally
Noetherian algebraic stack has locally Noetherian source. -/

/- Lemma 101.8.2 (2): an immersion of algebraic stacks into a locally
Noetherian algebraic stack is quasi-compact. -/

/- Lemma 101.8.2 (3): an immersion of algebraic stacks into a Noetherian
algebraic stack has Noetherian source. -/

end AlgebraicGeometry.AlgebraicStack
