/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.MorphismFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Ideal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import ReasLib.CategoryTheory.Limits.Shapes.Pullback.Graph

/-!
# Graph of a relative morphism as a Hilbert point

The graph of a morphism `f : Z_T ⟶ X_T` over `T` is the closed subspace
`Γ_f ⊂ (Z ×_B X)_T`. Under the standing hypotheses this yields a natural
transformation `Mor_B(Z, X) ⟶ Hilb_{Z ×_B X / B}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.Quot (fiber fiberMap)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {Z B X : AlgebraicSpace S}

/-- The structure morphism `(Z ×_B X) ⟶ B`. -/
abbrev productHom (z : Z ⟶ B) (x : X ⟶ B) : pullback z x ⟶ B :=
  pullback.fst z x ≫ z

-- The private map is unfolded by the exposed product comparison.
set_option backward.privateInPublic true in
/-- The map between pullbacks over `Z` induced by swapping the factors of `T ×_B Z`. -/
private abbrev productFiberIso_symmetryMap (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :
    pullback (pullback.fst z x) (pullback.snd σ.hom z) ⟶
      pullback (pullback.fst z x) (pullback.fst z σ.hom) :=
  pullback.map (pullback.fst z x) (pullback.snd σ.hom z)
    (pullback.fst z x) (pullback.fst z σ.hom)
    (𝟙 (pullback z x)) (pullbackSymmetry σ.hom z).hom (𝟙 Z)
    ((Category.comp_id (pullback.fst z x)).trans (Category.id_comp (pullback.fst z x)).symm)
    ((Category.comp_id (pullback.snd σ.hom z)).trans
      (pullbackSymmetry_hom_comp_fst σ.hom z).symm)

-- The exposed comparison uses the private concrete pullback map in its definition.
set_option backward.privateInPublic true in
/-- The canonical identification `(Z_T ×_T X_T) ≅ (Z ×_B X)_T`. -/
def productFiberIso (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B) :
    pullback (pullback.fst σ.hom z) (pullback.fst σ.hom x) ≅
      fiber (productHom z x) σ :=
  pullbackRightPullbackFstIso σ.hom x (pullback.fst σ.hom z) ≪≫
    pullback.congrHom
      (pullback.condition :
        pullback.fst σ.hom z ≫ σ.hom = pullback.snd σ.hom z ≫ z)
      (rfl : x = x) ≪≫
    (pullbackRightPullbackFstIso z x (pullback.snd σ.hom z)).symm ≪≫
    pullbackSymmetry (pullback.snd σ.hom z) (pullback.fst z x) ≪≫
    asIso (productFiberIso_symmetryMap z x σ) ≪≫
    pullbackRightPullbackFstIso z σ.hom (pullback.fst z x)

/-- The graph of a relative morphism, transported to `(Z ×_B X)_T`. -/
def graphImmersion (z : Z ⟶ B) (x : X ⟶ B) (σ : SchemeOver B)
    (b : BaseChangeMorphism z x σ.hom) :
    pullback σ.hom z ⟶ fiber (productHom z x) σ :=
  pullback.graph (pullback.fst σ.hom z) (pullback.fst σ.hom x) b.left (Over.w b) ≫
    (productFiberIso z x σ).hom

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
