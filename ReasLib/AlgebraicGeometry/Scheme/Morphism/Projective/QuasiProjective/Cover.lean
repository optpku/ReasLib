/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.QuasiProjective
import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ProjectiveSpace

/-!
# Quasi-projective morphisms on open covers

This file relates local quasi-projectivity to H-quasi-projectivity after restriction to an open
cover of the target.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

end AlgebraicGeometry
