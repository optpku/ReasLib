/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Over

/-!
# Representability by algebraic spaces affine or of finite presentation over a base

A functor on `(Sch/B)ᵒᵖ` is an algebraic space affine over `B` when it is
isomorphic to `yonedaOver π` for an affine morphism `π : X ⟶ B`. Finite
presentation over `B` is the analogous condition with `FinitePresentation π`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Relative representability predicates and their comparison API. -/

