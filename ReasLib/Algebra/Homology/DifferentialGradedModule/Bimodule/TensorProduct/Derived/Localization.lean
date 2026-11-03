/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.PropertyP
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Inverted

/-!
# Underived Models for Derived Tensor Products

If the left module underlying a differential graded bimodule has property P, tensoring by that
bimodule preserves quasi-isomorphisms. Consequently every object computes the derived tensor
product and the canonical comparison with ordinary tensoring is invertible.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]

section General

variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

end General

/- The regular-cell property-P owner requires the bimodule carrier to agree with the left DGA
carrier.  The source-module carrier and the right DGA carrier remain independent. -/
section LeftCarrier

variable {A : CochainDGAlgebra.{u, v} R} {B : CochainDGAlgebra.{u, y} R}

end LeftCarrier

end DifferentialGradedBimodule.Tensor
