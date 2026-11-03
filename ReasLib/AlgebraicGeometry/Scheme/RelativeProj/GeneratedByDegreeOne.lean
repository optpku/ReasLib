/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.AffineOpenBaseChange
public import ReasLib.RingTheory.GradedAlgebra.GeneratedBy

/-!
# Degree-one generation of graded algebra sheaves

This module owns affine-local generation in degree one over the structure sheaf of a scheme.
Generation over the degree-zero part alone is the weaker ring-level property
`GradedAlgebra.GeneratedBy grading 1`; passing from that property to this intrinsic predicate
also requires a compatible section model and surjectivity onto degree zero.
-/

@[expose] public section

open AlgebraicGeometry
open Opposite

universe u

namespace SheafOfModules.RingedSite.GradedAlgebraSheaf

end SheafOfModules.RingedSite.GradedAlgebraSheaf
