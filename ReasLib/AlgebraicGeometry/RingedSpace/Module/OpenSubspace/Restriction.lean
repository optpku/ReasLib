/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Category
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Composition
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Restriction of modules to open subspaces

This file provides restriction functors for modules on a ringed space, both from the ambient
space and between nested open subspaces.  It also exposes the morphisms of restricted ringed
spaces and their functorial comparison API.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open ComplexShape
open TopologicalSpace
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- Restriction of `𝒪_X`-modules from `X` to the open subspace `U`. -/
@[stacks 08DP "restriction to an open subspace"]
abbrev moduleRestrictionToOpen (X : RingedSpace.{u}) (U : Opens X.carrier) :
    RingedSpace.Modules X ⥤ openSubspaceModuleCategory X U :=
  RingedSpace.Hom.pullback (X.ofRestrict U.isOpenEmbedding)

/-- Restriction of cochain complexes of `𝒪_X`-modules to the open subspace `U`. -/
abbrev moduleRestrictionComplexToOpen (X : RingedSpace.{u}) (U : Opens X.carrier) :
    CochainComplex (RingedSpace.Modules X) ℤ ⥤
      CochainComplex (openSubspaceModuleCategory X U) ℤ :=
  letI : Functor.IsLeftAdjoint (moduleRestrictionToOpen X U) :=
    (RingedSpace.Hom.pullbackPushforwardAdjunction (X.ofRestrict U.isOpenEmbedding)).isLeftAdjoint
  (moduleRestrictionToOpen X U).mapHomologicalComplex (up ℤ)

/-- The cochain complex obtained by restricting `K` to the open subspace `U`. -/
abbrev restrictedComplexOnOpen
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    (K : CochainComplex (RingedSpace.Modules X) ℤ) :
    CochainComplex (openSubspaceModuleCategory X U) ℤ :=
  (moduleRestrictionComplexToOpen X U).obj K

/-- The morphism of restricted ringed spaces induced by `f : X ⟶ Y` and an open subset
`V ⊆ Y`. -/
@[stacks 08DP "morphism restricted over an open subspace"]
noncomputable def restrictedMorphismToOpen
    {X Y : RingedSpace.{u}} (f : X ⟶ Y) (V : Opens Y.carrier) :
    X.restrict (preimageOpen f V).isOpenEmbedding ⟶ Y.restrict V.isOpenEmbedding :=
  ⟨PresheafedSpace.IsOpenImmersion.lift
    (Y.ofRestrict V.isOpenEmbedding).hom
    ((X.ofRestrict (preimageOpen f V).isOpenEmbedding).hom ≫ f.hom)
    (fun _ ⟨x, hx⟩ ↦ ⟨⟨f.hom.base x.1, x.2⟩, hx⟩)⟩

/-- The morphism of restricted ringed spaces induced by an inclusion of opens `W ⊆ U`. -/
@[stacks 08DP "morphism between restricted open subspaces"]
noncomputable def restrictedMorphismBetweenOpens
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    X.restrict W.isOpenEmbedding ⟶ X.restrict U.isOpenEmbedding :=
  ⟨PresheafedSpace.IsOpenImmersion.lift
    (X.ofRestrict U.isOpenEmbedding).hom
    (X.ofRestrict W.isOpenEmbedding).hom
    (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, h w.2⟩, hw⟩)⟩

/-- Restriction of `𝒪_U`-modules from `U` to the smaller open subspace `W ⊆ U`. -/
@[stacks 08DP "restriction between open subspaces"]
abbrev moduleRestrictionBetweenOpens
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    openSubspaceModuleCategory X U ⥤ openSubspaceModuleCategory X W :=
  RingedSpace.Hom.pullback (restrictedMorphismBetweenOpens X h)

/-- The canonical isomorphism identifying direct restriction from `X` with iterated restriction
through an intermediate open. -/
@[stacks 08DP "composition isomorphism for restrictions to open subspaces"]
noncomputable def OpenSubspace.Restriction.compIso
    (X : RingedSpace.{u}) {W U : Opens X.carrier} (h : W ≤ U) :
    moduleRestrictionToOpen X U ⋙ moduleRestrictionBetweenOpens X h ≅
      moduleRestrictionToOpen X W :=
  (RingedSpace.Hom.pullbackCompIso
      (restrictedMorphismBetweenOpens X h) (X.ofRestrict U.isOpenEmbedding)).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback
      (InducedCategory.hom_ext
        (PresheafedSpace.IsOpenImmersion.lift_fac (X.ofRestrict U.isOpenEmbedding).hom
          (X.ofRestrict W.isOpenEmbedding).hom
          (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, h w.2⟩, hw⟩))))

/-- Iterated restriction through nested opens `T ⊆ W ⊆ U` is canonically isomorphic to direct
restriction from `U` to `T`. -/
@[stacks 08DP "composition of restrictions between open subspaces"]
noncomputable def OpenSubspace.Restriction.betweenCompIso
    (X : RingedSpace.{u}) {T W U : Opens X.carrier}
    (hTW : T ≤ W) (hWU : W ≤ U) :
    moduleRestrictionBetweenOpens X hWU ⋙ moduleRestrictionBetweenOpens X hTW ≅
      moduleRestrictionBetweenOpens X (hTW.trans hWU) :=
  (RingedSpace.Hom.pullbackCompIso (restrictedMorphismBetweenOpens X hTW)
      (restrictedMorphismBetweenOpens X hWU)).symm ≪≫
    eqToIso (congrArg RingedSpace.Hom.pullback
      (InducedCategory.hom_ext
        (PresheafedSpace.IsOpenImmersion.lift_uniq (X.ofRestrict U.isOpenEmbedding).hom
          (X.ofRestrict T.isOpenEmbedding).hom
          (fun _ ⟨t, ht⟩ ↦ ⟨⟨t.1, (hTW.trans hWU) t.2⟩, ht⟩)
          ((restrictedMorphismBetweenOpens X hTW).hom ≫
            (restrictedMorphismBetweenOpens X hWU).hom)
          ((Category.assoc _ _ _).trans
            ((congrArg
                (fun k ↦ (restrictedMorphismBetweenOpens X hTW).hom ≫ k)
                (PresheafedSpace.IsOpenImmersion.lift_fac (X.ofRestrict U.isOpenEmbedding).hom
                  (X.ofRestrict W.isOpenEmbedding).hom
                  (fun _ ⟨w, hw⟩ ↦ ⟨⟨w.1, hWU w.2⟩, hw⟩))).trans
              (PresheafedSpace.IsOpenImmersion.lift_fac (X.ofRestrict W.isOpenEmbedding).hom
                (X.ofRestrict T.isOpenEmbedding).hom
                (fun _ ⟨t, ht⟩ ↦ ⟨⟨t.1, hTW t.2⟩, ht⟩)))))))

end AlgebraicGeometry.RingedSpace
