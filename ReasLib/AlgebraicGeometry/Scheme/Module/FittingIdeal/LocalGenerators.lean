/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Generated
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Stalk
public import ReasLib.RingTheory.FittingIdeal.LocalGenerators

/-!
# Local generators and Fitting ideal sheaves

Fitting ideals characterize the number of sections needed to generate a finite-type
quasicoherent module on a neighborhood of a point.
-/

@[expose] public section

open AlgebraicGeometry
open scoped FittingIdeal

universe u

namespace AlgebraicGeometry.Scheme

namespace fittingIdealSheaf

end fittingIdealSheaf

end AlgebraicGeometry.Scheme
