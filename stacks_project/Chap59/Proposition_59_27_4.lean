/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Cohomology.BigSmall
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

/- Proposition 59.27.4: the restriction of an abelian sheaf from the big
   étale site of a scheme to its small étale site is a sheaf, and their
   étale cohomology agrees in every degree. -/

