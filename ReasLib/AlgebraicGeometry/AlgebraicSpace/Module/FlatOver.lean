/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSquare
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.StalkFlatness


/-!
# Imports for relative flatness of modules on algebraic spaces

This module re-exports étale scheme squares, the imports for restricting
module sheaves to schemes, and the scheme module imports for stalkwise
flatness. These provide the setting for testing relative flatness on étale
scheme charts, where a module stalk is viewed over the local ring at the
image point.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.Modules
