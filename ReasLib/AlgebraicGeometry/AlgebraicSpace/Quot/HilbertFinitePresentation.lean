/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Hilbert
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Ample.Relative

/-!
# Separatedness and finite presentation of Hilbert Quot loci

The fixed Hilbert locus for a finitely presented module and a relatively ample
invertible module is represented by an algebraic space separated and of finite
presentation over the base.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

end AlgebraicGeometry.AlgebraicSpace.Quot
