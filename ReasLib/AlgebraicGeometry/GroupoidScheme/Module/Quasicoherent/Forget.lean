/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent

/-!
# Forgetting equivariance from quasi-coherent modules

This module defines the functor from equivariant quasi-coherent modules on a
groupoid scheme to quasi-coherent modules on its object scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidScheme.QCoh
