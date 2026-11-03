/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback.EtalePrincipal
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom TopologicalSpace

universe u

/- Lemma 82.13.2. For an étale morphism of good algebraic spaces with integral
 target, pullback of a principal divisor is the locally finite unweighted sum
 of the principal divisors on the reduced irreducible components of the source,
 pushed forward along their closed immersions. -/

