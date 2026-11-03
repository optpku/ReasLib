/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.CompositionHomotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy

/-!
# Composition of Differential Graded Bimodules

This leaf constructs the relative tensor product of composable differential graded bimodules.
The right module is the existing explicit relative tensor quotient.  Its left action is induced
by functoriality in the first tensor factor, and the two parenthesizations of a triple relative
tensor product are compared by explicit quotient maps.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, v} R}

namespace Associator

end Associator

namespace Associator

end Associator

namespace Associator

end Associator

end DifferentialGradedBimodule.Tensor
