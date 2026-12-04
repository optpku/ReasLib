/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChernClass.Theory
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Filtration.Invertible

/-!
# Imports for the Chern class splitting principle

This module re-exports the general Chern class theory module, rank
conditions on finite locally free scheme modules, and filtrations whose
successive quotients are invertible sheaves. Such quotients play the
role of line bundles in splitting-principle arguments.
-/

@[expose] public section

open CategoryTheory

universe u v w x y

namespace AlgebraicGeometry.ChernClass.CohomologyTheory

end AlgebraicGeometry.ChernClass.CohomologyTheory
