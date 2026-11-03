/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.EtaleSite
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.AlgebraicSpace
import StacksCheckRecall

/-!
# Lemma 87.34.3

An étale morphism of formal algebraic spaces, representable by algebraic spaces,
induces a cocontinuous and continuous functor of small étale sites. Its associated
inverse image agrees with that of the canonical morphism of small étale topoi.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace

universe u

/- Lemma 87.34.3: étale postcomposition on the small étale sites of reductions is cocontinuous. -/

