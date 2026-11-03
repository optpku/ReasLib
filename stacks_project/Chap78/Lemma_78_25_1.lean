/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Restriction
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 78.25.1. The induced morphism of quotient stacks is fully faithful if
and only if the source arrow space is the restriction of the target arrow space
along the object map. -/

