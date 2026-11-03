/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Lift.EtaleLocalIso

/-!
# Étale-local isomorphism of smooth cartesian lifts along a thickening
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicStack Limits Bicategory
open scoped Bicategory

universe u

/- Lemma 106.6.6. Smooth cartesian lifts across a thickening of algebraic stacks
admit an étale-local comparison agreeing with the initial diagram over the common
closed algebraic space. -/

