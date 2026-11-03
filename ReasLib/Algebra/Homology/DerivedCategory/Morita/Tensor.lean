/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.Morita.Tilting
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.DegreeZero
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DerivedMorita.Tensor

/-!
# Derived Morita Equivalences Realized by Tensor Functors

The DG theorem is the reusable core.  Its ordinary-algebra specialization uses the canonical
degree-zero DGA models and transports the resulting tensor functor back to ordinary derived
categories.
-/

@[expose] public section

noncomputable section

universe uR uA uB

open CategoryTheory
open scoped ModuleCat.Algebra

namespace DerivedCategory.Morita

variable {R : Type uR} [CommRing R]

end DerivedCategory.Morita
