/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.SchematicLocus.FiniteEtale
import StacksCheckRecall

/-!
# Dense schematic locus from a finite étale quasi-separated scheme cover

A finite étale surjective morphism from a quasi-separated scheme onto an algebraic
space forces the schematic locus to contain every codimension-zero point, hence to
be a dense open subspace which is a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.13.2: Let S be a scheme. Let X be an algebraic space over S.
If there exists a finite, étale, surjective morphism U → X where U is a
quasi-separated scheme, then there exists a dense open subspace X' of X which
is a scheme. More precisely, every point x of codimension 0 in X is contained
in X'. -/

end AlgebraicGeometry.AlgebraicSpace
