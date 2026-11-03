/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Open.SchemeTheoreticDensity.StructureSheaf
import StacksCheckRecall

/-!
# Structure-sheaf characterization of scheme-theoretic density

An open immersion of algebraic spaces is scheme-theoretically dense if and only
if the direct-image structure-sheaf map is a monomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 67.17.5: Let `S` be a scheme. Let `ι : U ⟶ X` be an open immersion of
algebraic spaces over `S`. Then `U` is scheme-theoretically dense in `X` if and
only if `structureSheafMap ι : 𝒪_X ⟶ ι_* 𝒪_U` is a monomorphism. -/

end AlgebraicGeometry.AlgebraicSpace
