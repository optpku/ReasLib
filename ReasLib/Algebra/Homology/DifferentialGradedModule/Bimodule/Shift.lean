/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.GradedHom

/-!
# Shift Comparisons for Tensor and Internal Hom

The two comparisons in this file are generated from the canonical homogeneous identity maps
and the enriched map operations of relative tensor and fixed-source internal Hom.  This makes
the absence of additional signs part of the reusable construction rather than an ambient
`CommShift` assumption.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

namespace Tensor

variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

end Tensor

end DifferentialGradedBimodule
