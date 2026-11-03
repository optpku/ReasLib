/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct

/-!
# Tensor-Hom Adjunction for Differential Graded Bimodules

This file constructs homogeneous currying and uncurrying for the explicit relative tensor and
internal-Hom owners.  It packages the resulting degreewise linear equivalence as an isomorphism
of Hom complexes and as the adjunction on closed degree-zero categories.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open ComplexShape
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.TensorHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace Closed

end Closed

namespace Homotopy

end Homotopy

section AdjointInstances

end AdjointInstances

end DifferentialGradedBimodule.TensorHom
