/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.ProperDescent
import StacksCheckRecall

/-! # Descent of étale sheaves along proper hypercoverings -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open scoped Simplicial

/- Lemma 85.36.2. Inverse image along a proper hypercovering is fully faithful on
étale sheaves of sets, with cartesian essential image and canonical direct image
as quasi-inverse. -/

/- Lemma 85.36.2. Inverse image along a proper hypercovering is fully faithful on
étale sheaves of abelian groups, with cartesian essential image and canonical direct image
as quasi-inverse. -/

