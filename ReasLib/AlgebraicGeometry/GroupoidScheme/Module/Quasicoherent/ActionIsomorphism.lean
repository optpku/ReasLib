/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent

/-!
# Quasi-coherent modules and groupoid actions

This module re-exports the groupoid scheme and quasi-coherent pullback API from
`ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent`. It also provides
access to the two projections from the scheme of composable arrows and the
composition map, which are the maps used to express compatibility with composition.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

end AlgebraicGeometry.GroupoidScheme.QCoh
