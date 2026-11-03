/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap66.Lemma_66_31_1
public import stacks_project.Chap66.Lemma_66_31_3_LocallyProjective
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

/- Definition 66.31.2: let `S` be a scheme, let `X` be an algebraic space over `S`,
and let `F` be a quasi-coherent `𝒪_X`-module. We say `F` is locally projective if
the equivalent conditions of Lemma 66.31.1 are satisfied. -/

