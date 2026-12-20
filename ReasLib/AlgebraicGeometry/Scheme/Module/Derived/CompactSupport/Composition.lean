/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CompactSupport.Adjunction
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Composition
public import ReasLib.CategoryTheory.Pro.Presentation
public import ReasLib.CategoryTheory.Pro.Sequential.Diagonal
public import ReasLib.CategoryTheory.InverseSystem.Positive.Sequential
public import ReasLib.CategoryTheory.Pro.RepresentedHom

/-!
# Pro-object models for compact-support pushforward

The functor `pushforwardModel` sends a bounded coherent complex to the
pro-object presented by its given inverse system of bounded coherent complexes
on the target. The system is indexed by the positive integers. On morphisms
the construction uses the supplied maps of pro-objects, with the functor laws
provided by their compatibility with identities and composition.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open DerivedCategory
open CategoryTheory.ObjectProperty.FullSubcategory
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace CompactSupport

open Compactification.Of

/-- The pro-object in the bounded coherent derived category presented by a positive
inverse system. -/
noncomputable def coherentProObject (T : Scheme.{u})
    (A : PNatInverseSystem Dᵇ[SheafOfModules.isCoherent T.ringCatSheaf]) :
    Pro Dᵇ[SheafOfModules.isCoherent T.ringCatSheaf] :=
  (@Pro.lim Dᵇ[SheafOfModules.isCoherent T.ringCatSheaf] _
    (OrderDual ℕ+) _ _ _ _).obj A

/-- The compact-support functor determined by a functorial family of positive-system
presentations. -/
noncomputable def pushforwardModel
    {S : Scheme.{u}} [IsNoetherian S]
    {X Y : Scheme.FiniteTypeSeparatedOver S}
    (system : (K : Dᵇ[SheafOfModules.isCoherent (Over.left X.obj).ringCatSheaf]) →
      PNatInverseSystem Dᵇ[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf])
    (systemMap : ∀ {K L :
        Dᵇ[SheafOfModules.isCoherent (Over.left X.obj).ringCatSheaf]}, (K ⟶ L) →
      (coherentProObject (Over.left Y.obj) (system K) ⟶
        coherentProObject (Over.left Y.obj) (system L)))
    (systemMap_id : ∀ K, systemMap (𝟙 K) = 𝟙 _)
    (systemMap_comp : ∀ {K L M :
        Dᵇ[SheafOfModules.isCoherent (Over.left X.obj).ringCatSheaf]}
      (a : K ⟶ L) (b : L ⟶ M),
      systemMap (a ≫ b) = systemMap a ≫ systemMap b) :
    Dᵇ[SheafOfModules.isCoherent (Over.left X.obj).ringCatSheaf] ⥤
      Pro Dᵇ[SheafOfModules.isCoherent (Over.left Y.obj).ringCatSheaf] where
  obj K := coherentProObject (Over.left Y.obj) (system K)
  map a := systemMap a
  map_id K := systemMap_id K
  map_comp a b := systemMap_comp a b

end CompactSupport
end ModuleDerived
end Scheme
end AlgebraicGeometry
