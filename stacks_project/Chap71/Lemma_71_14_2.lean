/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ample.Relative.SchemeComparison
import StacksCheckRecall

open CategoryTheory

universe u

/- Lemma 71.14.2: Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Let `L` be an invertible `𝒪_X`-module. Assume `Y` is
a scheme. Then `L` is ample on `X/Y` in the sense of Definition 71.14.1 if and
only if `X` is a scheme and `L` is ample on `X/Y` in the sense of Morphisms,
Definition 29.37.1. -/

