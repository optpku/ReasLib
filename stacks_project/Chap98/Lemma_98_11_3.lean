/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicStack.LimitPreserving
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 98.11.3: let `S` be a scheme and let `X` be an algebraic stack over
`S`. The following are equivalent: `X` is a stack in setoids and
`X ⟶ (Sch/S)_fppf` is limit preserving on objects; `X` is a stack in setoids
and limit preserving; `X` is representable by an algebraic space locally of
finite presentation over `S`. -/

