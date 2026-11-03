/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Hom
import StacksCheckRecall

/-! # The finite-part functor is an fppf sheaf -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 79.12.1 (1): for an arbitrary morphism of algebraic spaces over a scheme,
the finite-part presheaf satisfies the fppf sheaf condition. -/

/- Lemma 79.12.1 (2): morphisms from any algebraic space to the finite-part sheaf
are canonically in bijection with pairs consisting of a morphism to the target
and an open of its fibre product whose projection is finite. -/

