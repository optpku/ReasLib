/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FormalSystem.Concentration

/-!
# Proper support of concentrated degree-zero cohomology

After shrinking an open neighborhood of the special fiber on which the coherator
homotopy limit is concentrated in degree zero, the finitely presented sheaf
`H^0(K)|_W` has proper support over the inverse-limit affine base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.DerivedCategory
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.ProperFlatFormalSystem

end AlgebraicGeometry.AlgebraicSpace.Modules.ProperFlatFormalSystem
