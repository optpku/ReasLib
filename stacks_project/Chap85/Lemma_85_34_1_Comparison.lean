/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedComparison
public import stacks_project.Chap85.Lemma_85_34_1_Ringed

/-! # Fppf–étale comparison square of ringed topoi

The total comparisons and the genuine augmentations carry the canonical structure-sheaf maps.
The degree-zero cartesian section map is retained for its direct consumers.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open CategoryTheory.SimplicialObject

