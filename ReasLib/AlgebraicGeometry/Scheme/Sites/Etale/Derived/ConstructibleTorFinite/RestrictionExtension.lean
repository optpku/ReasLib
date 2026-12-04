/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.ConstructibleTorFinite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Constructible

/-!
# Restriction and extension setup for constructible Tor-finite objects

This module re-exports constructible cohomology and the full subcategory cut
out by a locally finite Tor dimension condition. For an étale morphism
`j : U ⟶ X`, the setup uses the small étale sites of both schemes and the
left Kan extension along the opposite of the functor sending étale objects
over `U` to étale objects over `X` by composition with `j`.
-/

@[expose] public section

open CategoryTheory

universe u v r

namespace AlgebraicGeometry.Scheme.Etale.Derived

variable {U X : Scheme.{u}} {Λ : Type v} [CommRing Λ] [IsNoetherianRing Λ]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{v} Λ)]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over V) (ModuleCat.{v} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ),
  (smallEtalePullback f).op.HasLeftKanExtension F]
variable [Abelian (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [Abelian (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ V : X.Etale, Abelian (Sheaf (X.smallEtaleTopology.over V) (ModuleCat.{v} Λ))]
variable [∀ V : U.Etale, Abelian (Sheaf (U.smallEtaleTopology.over V) (ModuleCat.{v} Λ))]
variable [HasDerivedCategory.{r} (Sheaf X.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [HasDerivedCategory.{r} (Sheaf U.smallEtaleTopology (ModuleCat.{v} Λ))]
variable [∀ V : X.Etale,
  HasDerivedCategory.{r} (Sheaf (X.smallEtaleTopology.over V) (ModuleCat.{v} Λ))]
variable [∀ V : U.Etale,
  HasDerivedCategory.{r} (Sheaf (U.smallEtaleTopology.over V) (ModuleCat.{v} Λ))]
variable [∀ V : X.Etale, ((X.smallEtaleTopology.over V).W (A := ModuleCat.{v} Λ)).IsMonoidal]
variable [∀ V : U.Etale, ((U.smallEtaleTopology.over V).W (A := ModuleCat.{v} Λ)).IsMonoidal]
variable (j : U ⟶ X) [AlgebraicGeometry.Etale j]
variable [∀ F : U.Etaleᵒᵖ ⥤ ModuleCat.{v} Λ,
  (etaleRestriction j).op.HasLeftKanExtension F]

end AlgebraicGeometry.Scheme.Etale.Derived
