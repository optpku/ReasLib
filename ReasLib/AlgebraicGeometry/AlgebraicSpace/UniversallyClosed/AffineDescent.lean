/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed

/-!
# Algebraic space imports for affine descent

This module reexports affineness for algebraic spaces and their morphisms,
along with the modules for surjective and universally closed morphisms.
Affineness of a morphism is tested by pullback along maps from affine schemes.
Surjectivity concerns the underlying point map, and universal closedness asks
that the underlying point map of every base change be closed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsAffine

end AlgebraicGeometry.AlgebraicSpace.IsAffine
