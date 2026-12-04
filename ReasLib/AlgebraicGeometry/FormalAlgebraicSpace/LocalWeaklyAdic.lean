/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Types
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.WeaklyAdic


/-!
# Local type conditions and weak adicity of formal algebraic spaces

This module re-exports the local type and affine weak adicity modules for
formal algebraic spaces. These imports bring together the étale atlas
framework for local conditions and the affine presentations used to study
weak adicity.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

namespace IsLocallyWeaklyAdic

end IsLocallyWeaklyAdic

end AlgebraicGeometry.FormalAlgebraicSpace
