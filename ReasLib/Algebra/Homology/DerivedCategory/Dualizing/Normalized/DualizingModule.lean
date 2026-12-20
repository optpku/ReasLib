/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized

/-!
# The module associated to a normalized dualizing complex

For a commutative Noetherian local ring `A`, `dualizingModule` takes the
cohomology of a normalized dualizing complex in degree minus the Krull
dimension of `A`. The definition converts the dimension to a natural number
before negating it as a cohomological degree.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

/-- The dualizing module associated to a normalized dualizing complex is its cohomology
in degree minus the Krull dimension of the ring. -/
noncomputable def dualizingModule
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A)))
    (ω : DerivedCategory (ModuleCat.{u} A))
    (hω : ω.IsNormalizedDualizingComplex H) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A)
    (-(((ringKrullDim A).unbotD 0).toNat : ℤ))).obj ω

end CategoryTheory.DerivedCategory.IsNormalizedDualizingComplex

end
