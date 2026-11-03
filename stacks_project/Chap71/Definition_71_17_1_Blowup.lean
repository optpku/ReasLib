/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.RelativeProj
public import stacks_project.Chap67.Lemma_67_13_1_Correspondence
public import stacks_project.Chap71.Definition_71_17_1_Rees
public import stacks_project.Chap71.Lemma_71_6_12_Pullback
public import stacks_project.Chap71.Lemma_71_11_11_Twist

/-!
# Blowups of algebraic spaces in quasi-coherent ideal sheaves

A chosen blowup of an algebraic space `X` in a quasi-coherent ideal sheaf `I`
is a relative projective spectrum of the Rees algebra of `I`. The center is the
closed subspace cut out by `I`, and the exceptional divisor is the inverse image
of that center.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

