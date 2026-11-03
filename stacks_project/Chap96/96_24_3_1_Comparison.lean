/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.AffineRingedComparison
public import stacks_project.Chap96.Lemma_96_8_1_RingedSite
public import stacks_project.Chap96.Lemma_96_24_3

/-!
# Affine comparison of associated ringed topoi

The canonical ringed-topos comparison is induced by the affine inclusion and
the restriction of the lifted structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

