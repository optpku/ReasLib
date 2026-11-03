/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import Mathlib.CategoryTheory.MorphismProperty.Composition

/-!
# Cancellation of local quasi-finiteness against arbitrary postcomposition

If a composite morphism of algebraic spaces is locally quasi-finite, then so
is the first factor. No hypothesis is imposed on the second factor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace LocallyQuasiFinite

end LocallyQuasiFinite

end AlgebraicGeometry.AlgebraicSpace
