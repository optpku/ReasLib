/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.OpennessOfVersality
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces TopologicalSpace
open AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids

universe u

/- Lemma 99.13.9
The stack of finite-presentation, flat, proper algebraic spaces satisfies openness
of versality over every Noetherian base scheme, and in particular over Spec ℤ.
-/

