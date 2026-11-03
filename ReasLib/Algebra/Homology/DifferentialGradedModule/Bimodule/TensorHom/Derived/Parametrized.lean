/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Bifunctor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived.Bifunctor
public import ReasLib.CategoryTheory.Adjunction.Parametrized.Localization
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Parametrized Derived Tensor-Hom Adjunction

This leaf upgrades the fixed-strict-bimodule derived tensor-Hom adjunction to a parametrized
adjunction over the full derived category of bimodules.  Choosing a strict representative is
confined to the construction of the pointwise adjunction; downstream users work with the
derived-bimodule parameter itself.  The adjunction-facing layer intentionally uses the common
carrier universe required by the current internal-Hom owner; the tensor-only bifunctor remains
available at independent carrier universes in `Tensor.derivedBifunctor`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v w x

namespace DifferentialGradedBimodule.TensorHom.Derived

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

section AdjointInstances

end AdjointInstances

end DifferentialGradedBimodule.TensorHom.Derived
