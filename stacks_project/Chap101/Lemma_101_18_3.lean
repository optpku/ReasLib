/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypePoints.Smooth
import StacksCheckRecall

/-!
# Identification of finite-type points of an algebraic stack

The finite-type points of an algebraic stack are the images of closed points of
schemes under smooth morphisms, and the same description holds if those schemes
are required to be affine.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.18.3 (1): Let `X` be an algebraic stack. The finite-type points of
`X` are the union of the images `Points.mapSlice φ '' closedPoints U.left` as
`U` ranges over schemes and `φ : GroupoidsOver.slice U ⟶ X` ranges over smooth
morphisms. -/

/- Lemma 101.18.3 (2): Let `X` be an algebraic stack. The same identification
of `finiteTypePoints X` holds if `U` ranges only over affine schemes smooth over
`X`. -/

/- Membership in `finiteTypePoints X` is equivalent to being the image of a
closed point under a smooth morphism from a scheme. -/

/- Membership in `finiteTypePoints X` is equivalent to being the image of a
closed point under a smooth morphism from an affine scheme. -/

/- The image of the closed points of a scheme under a smooth morphism to `X`
consists of finite-type points of `X`. -/

end AlgebraicGeometry.AlgebraicStack
