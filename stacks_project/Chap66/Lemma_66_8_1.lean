/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Constructible
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Topology

universe u

/- Lemma 66.8.1: for a subset of the points of an algebraic space, local constructibility
along every étale scheme morphism, constructibility along every affine étale scheme morphism,
and local constructibility along one surjective étale scheme morphism are equivalent. -/

