/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.HomotopyLimit
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

/- Example 75.19.5 (1): the coherator carries an ambient homotopy limit of a sequential
inverse system of quasi-coherent sheaves to its homotopy limit in `DerivedQCoh X`. -/

/- Example 75.19.5 (2): an ambient homotopy limit of a sequential inverse system of
quasi-coherent sheaves has affine-étale hypercohomology only in degrees `0` and `1`. -/

/- Example 75.19.5 (3): the coherator of an ambient homotopy limit of a sequential inverse
system of quasi-coherent sheaves lies in `Dᵇ_QCoh` and has vanishing cohomology sheaves in
negative degrees. -/

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
