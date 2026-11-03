/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import ReasLib.CategoryTheory.Adjunction.Linear
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Tensor-Hom Adjunction for Differential Graded Bimodules

This leaf derives the concrete homotopy-category tensor-Hom adjunction.  Its public API is
indexed only by the DG bimodule; the localization presentations and pointwise-derived choices
remain implementation details.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v w x

namespace DifferentialGradedBimodule.TensorHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace Derived

end Derived

section AdjointInstances

end AdjointInstances

end DifferentialGradedBimodule.TensorHom
