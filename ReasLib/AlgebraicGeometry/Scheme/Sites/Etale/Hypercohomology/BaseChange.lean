/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import Mathlib.CategoryTheory.Adjunction.CompositionIso

/-!
# Structure maps for base change in étale hypercohomology

An inverse system of schemes over a fixed scheme `S` comes with a
compatible map from each stage to `S`. This module names those maps and
constructs a map from the cone point to `S` by composing the projection
to a chosen stage with that stage's structure map. These are the maps
along which a coefficient complex on the small étale site of `S` can
be pulled back.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})
variable [∀ i : I, HasSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (D.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S)
    (G : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [∀ {S T : Scheme.{u}} (f : T ⟶ S),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]
variable {S : Scheme.{u}}
variable [HasSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify S.smallEtaleTopology AddCommGrpCat.{u}]
variable (σ : D ⟶ (const (OrderDual I)).obj S)
variable (K : CochainComplex (Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) ℤ)

/-- The structure morphism from a stage of an inverse system over `S` to `S`. -/
abbrev structureMap (i : I) : D.obj (OrderDual.toDual i) ⟶ S :=
  σ.app (OrderDual.toDual i)

variable [Nonempty I]
variable [IsDirected I (· ≤ ·)]
variable (c : Cone D)
variable [HasSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify c.pt.smallEtaleTopology AddCommGrpCat.{u}]

/-- The morphism from the limiting cone point to the base scheme induced by `σ`. -/
def limitStructureMap : c.pt ⟶ S :=
  c.π.app (OrderDual.toDual (Classical.choice ‹Nonempty I›)) ≫
    structureMap D σ (Classical.choice ‹Nonempty I›)

variable [HasExt.{u} (Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u}
    (Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [Functor.HasRightDerivedFunctor
    (Functor.RightDerived.Cochain.toDerived
      (siteAbelianSectionsFunctor c.pt.smallEtaleTopology (globalEtale c.pt)))
    (HomologicalComplex.quasiIso
      (Sheaf c.pt.smallEtaleTopology AddCommGrpCat.{u}) (ComplexShape.up ℤ))]
variable [∀ i : I, IsGrothendieckAbelian.{u}
    (Sheaf (((const (OrderDual I)).obj c.pt).obj (OrderDual.toDual i)).smallEtaleTopology
      AddCommGrpCat.{u})]
variable [∀ i : I,
    Functor.HasRightDerivedFunctor
      (Functor.RightDerived.Cochain.toDerived
        (siteAbelianSectionsFunctor
          (((const (OrderDual I)).obj c.pt).obj (OrderDual.toDual i)).smallEtaleTopology
          (globalEtale (((const (OrderDual I)).obj c.pt).obj (OrderDual.toDual i)))))
      (HomologicalComplex.quasiIso
        (Sheaf (((const (OrderDual I)).obj c.pt).obj (OrderDual.toDual i)).smallEtaleTopology
          AddCommGrpCat.{u})
        (ComplexShape.up ℤ))]
variable (a p : ℤ)

end AlgebraicGeometry.Scheme.Etale

end
