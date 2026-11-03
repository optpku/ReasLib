/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DegreeZero.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived Tensor Functors for Ordinary Algebras

This file transports the DG-derived tensor functor for degree-zero DG algebras across the
canonical equivalences with ordinary derived categories of right modules.
-/

@[expose] public section

noncomputable section

universe u uA uB v w

open CategoryTheory
open scoped ModuleCat.Algebra

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : Type uA} {B : Type uB} [Ring A] [Ring B] [Algebra R A] [Algebra R B]

section

end

end DifferentialGradedBimodule.Tensor
