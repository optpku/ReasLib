/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SpaceHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IsomFunctor

/-!
# Space-level invertible Hom pairs of quasi-coherent modules

This module restricts space-level Hom pairs to those pairs `(h, u)` for which
`u : F_T ⟶ G_T` is an `𝒪_{X_T}`-module isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace SpaceIsom

end SpaceIsom

namespace SpaceIsom

end SpaceIsom

end AlgebraicGeometry.AlgebraicSpace.Modules
