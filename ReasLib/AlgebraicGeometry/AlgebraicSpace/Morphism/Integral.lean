/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.UniversallyClosed

/-!
# Integral morphisms of algebraic spaces

A morphism of algebraic spaces is integral if and only if it is affine and
universally closed.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Affine

end Affine

namespace UniversallyClosed

end UniversallyClosed

namespace IsIntegralHom

end IsIntegralHom

end AlgebraicGeometry.AlgebraicSpace
