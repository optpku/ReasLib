/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalLifts.Sheaf

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver

open scoped Bicategory

universe u

/- Lemma 106.7.2. For an algebraic stack with locally finitely presented inertia,
isomorphism classes of infinitesimal lifts form a sheaf on the big affine fppf
site of the thickened base. -/

