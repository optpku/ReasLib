/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.Algebraization
import StacksCheckRecall

/-!
# Artin's theorem on dilatations

A formal modification of the completion of a locally Noetherian algebraic
space along a closed subset algebraizes uniquely to a proper morphism that is
an isomorphism over the complementary open.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

universe u

/- Theorem 88.29.1 (1): every formal modification of the completion along
a closed subset algebraizes to a proper morphism which is an isomorphism
over the complementary open. -/

/- Theorem 88.29.1 (2): algebraizations of a formal modification are unique
up to a unique isomorphism over the target compatible with completion. -/

