/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Thickening
import StacksCheckRecall

/-!
# Open subspaces of thickenings of algebraic spaces

A thickening of algebraic spaces uniquely lifts open subspaces along the
closed subspace inclusion, recovering the original open as a fibre product.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.OpenSubspace

/- Lemma 76.9.3: Let `S` be a scheme. Let `i : X ⟶ X'` be a thickening of
algebraic spaces over `S`. For any open subspace `U ⊂ X` there exists a unique
open subspace `U' ⊂ X'` such that `U` is the fibre product `X ×_{X'} U'`. -/

end AlgebraicGeometry.AlgebraicSpace.OpenSubspace
