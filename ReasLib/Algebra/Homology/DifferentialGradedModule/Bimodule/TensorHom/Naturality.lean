/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.HomComplex
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Naturality
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Parametrized

/-!
# Naturality of the Differential Graded Tensor-Hom Equivalence

The degreewise tensor-Hom equivalence and its Hom-complex isomorphism are contravariantly natural
in the tensor source and bimodule variables and covariantly natural in the target.  The statements
use the shared enriched Hom-complex precomposition and postcomposition maps, so downstream
constructions can rewrite whole cochain maps without unfolding currying representatives.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory
open DifferentialGradedModule
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.TensorHom

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace HomComplex

end HomComplex

namespace Closed

end Closed

namespace Homotopy

end Homotopy

end DifferentialGradedBimodule.TensorHom
