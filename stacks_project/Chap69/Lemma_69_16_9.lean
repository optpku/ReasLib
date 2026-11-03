/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.AmpleCriterion
public import stacks_project.Chap69.Lemma_69_20_1_Tensor
import StacksCheckRecall

/-!
# Lemma 69.16.9

A Noetherian algebraic space with vanishing `H¹` of positive twists of every coherent
module by an invertible sheaf is a scheme, and the invertible sheaf is ample on every
representing scheme.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 69.16.9: a Noetherian algebraic space satisfying positive-twist first-cohomology
vanishing for every coherent module is a scheme, and the invertible module is ample. -/

