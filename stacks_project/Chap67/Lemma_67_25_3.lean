/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteTypePoints.Etale
import StacksCheckRecall

/-!
# Identification of finite-type points of an algebraic space

The finite-type points of an algebraic space are the images of closed points of
schemes under étale morphisms, and the same description holds if those schemes
are required to be affine.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.25.3 (1): The finite-type points are the union of the images of
closed points under all étale morphisms from schemes. -/

/- Lemma 67.25.3 (2): The same equality holds when the source schemes are
required to be affine. -/

end AlgebraicGeometry.AlgebraicSpace
