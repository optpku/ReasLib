/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.Basic

/-!
# Algebra-Tensor Comparisons for Composed Derived Tensor Functors

This leaf specializes the general composition comparison to the canonical algebra-tensor
bimodules and the literal ground-ring triple tensor.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DifferentialGradedBimodule.Tensor.Derived

variable {R : Type u} [CommRing R]

end DifferentialGradedBimodule.Tensor.Derived
