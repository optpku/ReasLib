/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution.FormalDisk
import StacksCheckRecall

/-!
# Morphisms that agree on field-valued points but fail to be invariant

The formal disk and the punctured-negation quotient of the affine line are reduced
quasi-separated algebraic spaces. Their coordinate-induced morphisms agree on all
field-valued points but are unequal, giving a set-theoretically invariant morphism
that is not invariant. Thus quasi-separatedness cannot replace local separatedness
in Lemma 83.5.11.
-/

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.AlgebraicSpace.AffineLineInvolution

universe u

/- Example 83.5.12 (1): The coordinate and negative-coordinate maps from the formal disk to the involution
quotient agree after pullback along every field-valued point. -/

/- Example 83.5.12 (2): The coordinate and negative-coordinate maps from the formal disk to the involution
quotient are unequal. -/

/- Example 83.5.12 (3): Every geometric point of the formal disk equalizes the identity and negation
after postcomposition with the coordinate-induced map to the involution quotient. -/

/- Example 83.5.12 (4): The identity and negation on the formal disk induce unequal morphisms after
postcomposition with the coordinate-induced map to the involution quotient. -/

