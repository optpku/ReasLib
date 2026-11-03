/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResolutionProperty.QuasiAffine
public import stacks_project.Chap75.Definition_75_28_1_ResolutionProperty
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 75.28.3: an affine or quasi-affine morphism of algebraic spaces over a
scheme transfers the resolution property from a quasi-compact quasi-separated
target to the source. -/

/- The affine special case. -/

