/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Cohomology

/-!
# Stage pullbacks and spaces-étale cohomology

Typed checks of the shared stage pullback, étale cohomology, and first-page
coefficient functors.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Functor
open scoped Simplicial

universe u

