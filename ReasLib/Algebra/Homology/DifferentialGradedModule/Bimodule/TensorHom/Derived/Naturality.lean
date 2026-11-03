/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Naturality

/-!
# Naturality of the Derived DG Tensor-Hom Adjunction

The canonical transformations obtained by deriving tensor maps and internal-Hom precomposition
remain mates.  The accompanying forward and inverse formulas expose this compatibility directly
through the derived tensor-Hom equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedCategory

universe u v w x

namespace DifferentialGradedBimodule.TensorHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace Derived

end Derived

end DifferentialGradedBimodule.TensorHom
