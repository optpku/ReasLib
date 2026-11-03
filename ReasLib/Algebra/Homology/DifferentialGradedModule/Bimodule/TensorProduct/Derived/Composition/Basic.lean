/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Algebra.Composition
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Left
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue

/-!
# Composition of Derived Tensor Functors of DG Bimodules

This leaf owns the shape-independent composition API for derived tensor functors of differential
graded bimodules. It separates the canonical comparison for the explicit relative tensor
bimodule from the hypotheses under which that comparison is invertible.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor.Derived

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, v} R}

/-! The explicit relative-tensor composition owner currently uses one common carrier universe
`v` (the `Tensor.mapKAssociator` API has this boundary).  Accordingly this leaf writes the
four DGBimodule levels explicitly; the five universe levels of the derived tensor API are
instantiated as `.{u, v, v, v, v}` at this composition boundary. -/

end DifferentialGradedBimodule.Tensor.Derived
