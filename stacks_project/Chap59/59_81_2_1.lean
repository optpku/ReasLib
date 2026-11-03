/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupSchemePresentation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory
open AlgebraicGeometry.GroupScheme
open scoped AlgebraicGeometry CategoryTheory.MonObj

/- 59.81.2.1: the short exact sequence 0 ⟶ underline(Z / ℓ Z)_A ⟶ G ⟶ H ⟶ 0
has the constant group scheme as the kernel of its presentation morphism. -/

/- The presentation morphism is faithfully flat, giving the surjectivity clause. -/

