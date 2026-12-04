/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RegularImmersion

/-!
# Regular closed immersions of schemes

This module re-exports the regular immersion API for schemes. A regular closed
immersion is a closed immersion whose defining ideal sheaf is regular. The
exported API also describes regular immersions by factoring them as regular
closed immersions into open subschemes of the target.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsRegularClosedImmersion

end AlgebraicGeometry.IsRegularClosedImmersion
