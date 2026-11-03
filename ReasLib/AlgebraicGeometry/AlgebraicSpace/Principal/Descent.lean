/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor.Descent

/-!
# Descent of principal homogeneous spaces

Explicit equivariant cocycle data for principal homogeneous spaces on an fppf
covering, together with global realizations recovering the full overlap data.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open GroupAlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.GroupAlgebraicSpace.Principal

variable {U : Scheme.{u}} {I : Type v} (Ui : I → Over U)
variable (H : GroupAlgebraicSpace (ofOver (Over.mk (𝟙 U))))

namespace DescentDatum

end DescentDatum

end AlgebraicGeometry.GroupAlgebraicSpace.Principal

