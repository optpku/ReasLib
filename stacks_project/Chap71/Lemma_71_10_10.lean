/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.RegularPullback
import StacksCheckRecall

/-!
# Lemma 71.10.10

A morphism of algebraic spaces for which pullbacks of meromorphic functions are defined
induces a canonical pullback map on meromorphic sections of any module sheaf, and regular
meromorphic sections of invertible sheaves remain regular after pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

/- Lemma 71.10.10 (1)
A morphism preserving meromorphic denominators canonically pulls back meromorphic sections
of every module sheaf on its target. -/

/- Lemma 71.10.10 (2)
Let `L` be an invertible `𝒪_Y`-module. A regular meromorphic section `s` of `L` pulls back
to a regular meromorphic section of `f^* L`. -/

