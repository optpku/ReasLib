/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf

/-!
# Lifts through projective-bundle morphisms of algebraic spaces

This leaf owns the concrete data of a morphism over the base of a relative
projective bundle of algebraic spaces.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle

variable {S : Scheme.{u}} {X P : AlgebraicSpace S}

/-- A lift of `f` through `π`, together with its specified triangle over the base. -/
structure Lift {T : AlgebraicSpace S} (π : P ⟶ X) (f : T ⟶ X) where
  /-- The morphism into the total space. -/
  hom : T ⟶ P
  /-- The triangle over the base commutes. -/
  fac : hom ≫ π = f

namespace Lift

/-- Construct a lift from a morphism into the total space and a commuting triangle. -/
def of {T : AlgebraicSpace S} {π : P ⟶ X} {f : T ⟶ X}
    (hom : T ⟶ P) (fac : hom ≫ π = f) : Lift π f :=
  ⟨hom, fac⟩

/-- Precomposing a lift by a morphism of test algebraic spaces gives the induced lift over
the composite base morphism. -/
def precomp {R T : AlgebraicSpace S} {π : P ⟶ X} {f : T ⟶ X}
    (σ : Lift π f) (g : R ⟶ T) : Lift π (g ≫ f) where
  hom := g ≫ σ.hom
  fac := (Category.assoc g σ.hom π).trans (congrArg (fun x ↦ g ≫ x) σ.fac)

/-- A lift determines the canonical section of the projective bundle obtained by base change
to its source. -/
def baseChangeSection {T : AlgebraicSpace S} {π : P ⟶ X} {f : T ⟶ X}
    (σ : Lift π f) : T ⟶ pullback π f :=
  pullback.lift σ.hom (𝟙 T) (σ.fac.trans (Category.id_comp f).symm)

/-- The canonical identity lift of a projective-bundle morphism along its own base map. -/
def identity (π : P ⟶ X) : Lift π π :=
  ⟨𝟙 P, Category.id_comp π⟩

/-- The morphism of the identity lift is the identity morphism. -/
@[simp]
theorem identity_hom (π : P ⟶ X) :
    (identity π).hom = 𝟙 P := rfl

end Lift

/-- The commuting triangle of a lift. -/
theorem Lift.fac_spec {T : AlgebraicSpace S} {π : P ⟶ X} {f : T ⟶ X}
    (σ : Lift π f) :
    σ.hom ≫ π = f := σ.fac

end AlgebraicGeometry.AlgebraicSpace.ProjectiveBundle
