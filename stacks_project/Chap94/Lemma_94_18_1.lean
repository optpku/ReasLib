/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ChangeOfSite
public import stacks_project.Chap66.Lemma_66_16_4_Etale
public import stacks_project.Chap78.Lemma_78_28_1
public import stacks_project.Chap94.Definition_94_12_2_DeligneMumford
public import stacks_project.Chap94.Definition_94_16_4_Smooth
public import stacks_project.Chap94.Definition_94_16_5_Quotient
public import stacks_project.Chap94.Theorem_94_17_3

/-!
# Lemma 94.18.1

Enlarging a big fppf site preserves representation by the same scheme,
representation by the inverse-image algebraic space, algebraicity, and the
Deligne–Mumford property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite

universe u v w uX vX uY vY

/- Lemma 94.18.1 (1): Inverse image along a scheme-compatible enlargement of big fppf sites
preserves representation by the specified scheme, viewed in the larger site. -/

/- Lemma 94.18.1 (2): Inverse image of a stack represented by an algebraic-space sheaf is
represented by the actual inverse-image sheaf, which is an algebraic space. -/

/- Lemma 94.18.1 (3): Inverse image along a scheme-compatible enlargement of big fppf sites
preserves algebraicity of stacks. -/

/- Lemma 94.18.1 (4): Inverse image along a scheme-compatible enlargement of big fppf sites
preserves the Deligne–Mumford property. -/

