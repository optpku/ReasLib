/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.EtaleProjective
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open scoped AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Proposition 77.5.1: A finitely presented quasi-coherent module flat at a point over a
locally finitely presented morphism of algebraic spaces admits affine étale pointed scheme
refinements with global sections projective over the target chart's ring. -/

