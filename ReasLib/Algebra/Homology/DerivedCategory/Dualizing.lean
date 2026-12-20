/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InjectiveAmplitude
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison.Natural
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom.Unit
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Dualizing complexes

For a commutative Noetherian ring `A`, `IsDualizingComplex` defines dualizing complexes
in the derived category of `A`-modules relative to a chosen closed monoidal structure.
It requires finite injective dimension, finitely generated cohomology in every degree,
and an isomorphism from the monoidal unit to the internal endomorphism object of the
complex given by currying its identity morphism.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidalCategory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

namespace CanonicalClosedPresentation

end CanonicalClosedPresentation

namespace IsCanonicalDualizingComplex

end IsCanonicalDualizingComplex

/-- A derived module complex over a Noetherian commutative ring is dualizing relative to a
selected closed-monoidal presentation when it has finite injective dimension, finite cohomology
modules in every degree, and invertible canonical homothety. -/
structure IsDualizingComplex
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    (K : DerivedCategory (ModuleCat.{u} A))
    (H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A))) : Prop where
  /-- The complex has finite injective dimension. -/
  finiteInjectiveDimension : K.HasFiniteInjectiveDimension
  /-- Every cohomology module of the complex is finite. -/
  finiteCohomology :
    ∀ i : ℤ, Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)
  /-- The homothety in the selected closed presentation is invertible. -/
  homothety_isIso :
    IsIso (@MonoidalClosed.curry'
      (DerivedCategory (ModuleCat.{u} A)) _ _ K K (H.closed K) (𝟙 K))

namespace IsDualizingComplex

/-- Construct the dualizing-complex property from its three defining conditions. -/
def ofConditions
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
    {K : DerivedCategory (ModuleCat.{u} A)}
    {H : MonoidalClosed (DerivedCategory (ModuleCat.{u} A))}
    (h_injective : K.HasFiniteInjectiveDimension)
    (h_finite :
      ∀ i : ℤ, Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K))
    (h_homothety :
      IsIso (@MonoidalClosed.curry'
        (DerivedCategory (ModuleCat.{u} A)) _ _ K K (H.closed K) (𝟙 K))) :
    K.IsDualizingComplex H :=
  ⟨h_injective, h_finite, h_homothety⟩

end IsDualizingComplex

end CategoryTheory.DerivedCategory
