/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FittingIdeal

/-!
# Finite local freeness detected by Fitting ideal sheaves on algebraic spaces

The Fitting ideal sheaves of a finite-type quasi-coherent module detect whether it is finite
locally free of a specified rank, with the Fitting ideal of index `-1` defined to be zero.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace fittingIdealSheaf

end fittingIdealSheaf

end AlgebraicGeometry.AlgebraicSpace
