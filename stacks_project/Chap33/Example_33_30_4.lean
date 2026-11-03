/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Picard

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Example 33.30.4: if `t` is a closed point of the projective line over a field and `U` is its
complement, then `Pic(U)` is additively equivalent to `ZMod` of the residue degree of `t`. -/

/- Restriction to the punctured projective line is surjective on Picard groups. -/

/- The punctured projective line has nontrivial Picard group when the removed point is not
rational over the base field. -/

/- A compatible embedding of the removed point's residue field into a field extension makes
the Picard group of the base-changed punctured projective line trivial. -/

