/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.LocallyProjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fpqc

/-!
# Locally projective modules and fpqc coverings of algebraic spaces

This module re-exports local projectivity on the small étale site, where the condition is
projectivity of the module of sections over each affine étale object. It also re-exports
pullback of modules along morphisms of algebraic spaces and fpqc covering families, which
are flat families admitting standard fpqc refinements after pullback to affine schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.Modules
namespace IsLocallyProjective

end IsLocallyProjective
end AlgebraicGeometry.AlgebraicSpace.Modules
