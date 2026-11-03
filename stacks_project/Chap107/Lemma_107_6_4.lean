/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension.Cogroupoid
import StacksCheckRecall

/-!
# Dimension of the local ring via a presenting cogroupoid

A compatible versal complete-local cogroupoid presentation computes the
local-ring dimension at a finite-type field-valued point as `2 dim A - dim B`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

open AlgebraicGeometry.GroupoidsOver.Predeformation
open FiberedCategoryOver.Groupoids
open CompleteLocalAlgCat
open GroupoidInFunctors
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 107.6.4. The local-ring dimension at a finite-type field-valued point
is twice the dimension of the object algebra minus the dimension of the arrow
algebra of a compatible versal cogroupoid presentation. -/

end AlgebraicGeometry.AlgebraicStack
