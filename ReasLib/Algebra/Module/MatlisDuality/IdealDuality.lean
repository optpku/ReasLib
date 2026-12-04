/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealDuality
public import ReasLib.Algebra.Module.MatlisDuality.FinitelyGenerated

/-!
# Ideal torsion and Matlis duality

This module re-exports the restriction of a module's linear forms to the submodule
annihilated by a given ideal. It also re-exports the imports for Matlis duality on
finitely generated modules over Artinian local rings, including the abelian category
of finitely generated modules and the natural map into the bidual.
-/

@[expose] public section

universe u v w

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
