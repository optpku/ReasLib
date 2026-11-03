/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.ResidueField
public import stacks_project.Chap68.Definition_68_11_2_ResidueField
public import stacks_project.Chap68.Definition_68_11_7_HenselianLocalRing

/-!
# Residue field of the henselian local ring of a decent algebraic space

The residue field of the henselian local ring of a decent algebraic space at a point
identifies with the residue field of the algebraic space at that point.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSpace

/- Lemma 68.11.10: The residue field of the henselian local ring of a decent
algebraic space at a point is the residue field of the algebraic space at that point. -/

